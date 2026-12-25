"""Rebuild the four-fermion proofs from the explicit source map and replay them."""
import argparse
import concurrent.futures as cf
import graphlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
HERE = Path("research/tangent")
AUDIT = HERE / "audit"
sys.path.insert(0, str(ROOT / "verification"))
import review


def sources():
    rows = (HERE / "sources.txt").read_text(encoding="utf-8").splitlines()
    files = {m: Path(p) for m, p in (line.split() for line in rows)}
    review.need(len(rows) == len(files) == len(set(files.values())) == 697,
                "Missing or duplicate module or source")
    local = set(HERE.rglob("*.lean")) - set(AUDIT.glob("*.lean"))
    review.need({p for p in files.values() if HERE in p.parents} == local and len(local) == 446,
                "New source coverage changed")
    graph = graphlib.TopologicalSorter()
    code = {}
    imports_by_name = {}
    for m, p in files.items():
        relative = Path(*m.split(".")).with_suffix(".lean")
        review.need(not p.is_absolute() and ".." not in p.parts and p.resolve().is_relative_to(ROOT)
                    and p.parts[-len(relative.parts):] == relative.parts, "Invalid path for " + m)
        code[m] = p.read_text(encoding="utf-8")
        review.need(not review.forbidden.search(code[m]), "Unexpected source form in " + m)
        imports = re.findall(r"^import (\S+)", code[m], re.M)
        for dep in imports:
            review.need(dep in files or dep.partition(".")[0] == "Mathlib", "Missing import " + dep)
        imports_by_name[m] = {d for d in imports if d in files}
        graph.add(m, *imports_by_name[m])
    graph.prepare()
    return files, code, graph, imports_by_name


def describe(imports):
    # This is a source-level diagnostic. The actual theorem types are checked in audit().
    for name in ("Seven.GlobalBound", "TTest", "TConclusion"):
        seen = set()
        todo = [name]
        while todo:
            current = todo.pop()
            if current not in seen:
                seen.add(current)
                todo.extend(imports[current])
        bridge = "includes" if "TBridge" in seen else "does not include"
        print(f"{name}: {len(seen)} modules, {bridge} TBridge", flush=True)


def external(packages):
    version = review.out("lean", "--version")
    print(version, flush=True)
    review.need("version 4.24.0" in version, "Unexpected Lean version")
    paths = []
    for dep in reversed(json.loads(review.read("lake-manifest.json"))["packages"]):
        path = packages.resolve() / dep["name"]
        review.need(review.out("git", "-C", path, "rev-parse", "HEAD") == dep["rev"],
                    "Unexpected revision for " + dep["name"])
        review.need(not review.out("git", "-C", path, "status", "--porcelain", "--untracked-files=no"),
                    "Tracked package changes for " + dep["name"])
        paths.append(str(path / ".lake/build/lib/lean"))
    return os.pathsep.join(paths)


def lean(env, *args):
    cmd = ["lean", "-j2", "-s65536", "-DwarningAsError=true", *args]
    proc = subprocess.run(cmd, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    review.need(proc.returncode == 0, "Failed " + str(args[-1]) + "\n" + proc.stdout)
    return proc.stdout


def compile_all(files, code, graph, tmp, env, workers):
    def build(m):
        p = files[m]
        target = tmp / (m.replace(".", "/") + ".olean")
        target.parent.mkdir(parents=True, exist_ok=True)
        msg = lean(env, "-R", p.parents[m.count(".")], "-o", target, p)
        expected = len(re.findall(r"^#print axioms ", code[m], re.M))
        review.need(len(review.dependencies(msg)) == expected, "Missing axiom output for " + m)
        return expected

    jobs = {}
    checked = queries = 0
    with cf.ThreadPoolExecutor(max_workers=workers) as pool:
        while graph.is_active():
            for m in graph.get_ready():
                jobs[pool.submit(build, m)] = m
            for job in cf.wait(jobs, return_when=cf.FIRST_COMPLETED).done:
                m = jobs.pop(job)
                queries += job.result()
                checked += 1
                graph.done(m)
                print(f"[{checked}/{len(files)}] {m}", flush=True)
    review.need(checked == len(files), "Incomplete build")
    print(f"{queries} in-source axiom queries", flush=True)


def audit(files, tmp, env):
    names = sorted(files)
    listing = tmp / "modules.txt"
    listing.write_text("\n".join(names) + "\n", encoding="utf-8")
    inventory = tmp / "Inventory.lean"
    prelude = "".join("import " + name + "\n" for name in names) + "import Lean\n"
    inventory.write_text(prelude + "def reviewModules : Array String := #" + json.dumps(names)
                         + "\n" + review.read(AUDIT / "Inventory.lean.in"), encoding="utf-8")
    log = lean(env, inventory)
    review.need(sorted(re.findall(r"^module (\S+) \d+$", log, re.M)) == names, "Incomplete inventory")
    print(log.strip().splitlines()[-1], flush=True)
    statements = AUDIT / "Statements.lean"
    msg = lean(env, statements)
    review.validate(review.read(statements), msg, 20)
    if msg != review.read(AUDIT / "statements.txt"):
        raise SystemExit("Review the changed types or axiom output.\n" + msg)
    print("20 theorem types and axiom lists match", flush=True)
    print(lean(env, "--run", AUDIT / "Replay.lean", listing), end="", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--packages", type=Path, default=Path(".lake/packages"))
    parser.add_argument("-j", "--jobs", type=int, default=2)
    parser.add_argument("--plan", action="store_true", help="check the source map only, without invoking Lean")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("Choose at least one compile worker")
    os.chdir(ROOT)
    files, code, graph, imports = sources()
    print("Source map covers 697 modules (446 new and 251 shared).", flush=True)
    if args.plan:
        describe(imports)
        return
    deps = external(args.packages)
    with tempfile.TemporaryDirectory(prefix="maat-tangent-") as home:
        tmp = Path(home)
        env = dict(os.environ, LEAN_PATH=str(tmp) + os.pathsep + deps)
        compile_all(files, code, graph, tmp, env, args.jobs)
        audit(files, tmp, env)
        review.need(sources()[:2] == (files, code), "Sources changed during verification")


if __name__ == "__main__":
    main()
