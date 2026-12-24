"""Audit the standalone FermionGeometry target from the repository root."""
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import review

LIB = Path("FermionGeometry")
HERE = Path("verification/geometry")
TEMPLATE = Path("verification/Inventory.lean.in")
STATEMENTS = HERE / "Statements.lean"


def sources():
    files = [LIB.with_suffix(".lean"), *sorted(LIB.rglob("*.lean"))]
    modules = [".".join(p.with_suffix("").parts) for p in files]
    review.need(len(modules) == 69, "Expected 68 source modules and the umbrella")
    imports = re.findall(r"^import (\S+)$", review.read(files[0]), re.M)
    review.need(sorted(imports) == sorted(modules[1:]), "Umbrella imports changed")
    names = []
    for path in [*files, STATEMENTS, TEMPLATE]:
        source = review.read(path)
        review.need(not review.forbidden.search(source), f"Unexpected source form in {path}")
        for mod in re.findall(r"^import (.+)$", source, re.M):
            review.need(mod in modules or mod.startswith("Mathlib."), f"Unexpected import {mod}")
        if path in files[1:]:
            # Each source module has a single namespace. Include names with primes.
            [namespace] = re.findall(r"^namespace (\S+)$", source, re.M)
            local = re.findall(r"^theorem (\S+)", source, re.M)
            names.extend(f"{namespace}.{n}" for n in local)
    review.need(len(names) == len(set(names)) == 504, "Theorem inventory changed")
    return modules, sorted(names)


def main(dest):
    modules, names = sources()
    dest.mkdir(parents=True, exist_ok=True)
    for dep in json.loads(review.read("lake-manifest.json"))["packages"]:
        path = Path(".lake/packages") / dep["name"]
        review.need(review.out("git", "-C", str(path), "rev-parse", "HEAD") == dep["rev"],
                    f"Revision mismatch in {path}")
        review.need(not review.out("git", "-C", str(path), "status", "--porcelain",
                                   "--untracked-files=no"), f"Tracked edits in {path}")
    built = Path(".lake/build/lib/lean")
    expected = [built / (m.replace(".", "/") + ".olean") for m in modules]
    actual = [*built.glob("FermionGeometry.olean"), *(built / LIB).rglob("*.olean")]
    review.need(sorted(expected) == sorted(actual), "Incomplete or stale geometry build")
    version = review.out("lake", "env", "lean", "--version")
    review.need("version 4.24.0" in version, version)
    print(version)

    def run(driver, output):
        proc = subprocess.run(["lake", "env", "lean", "-j2", "-DwarningAsError=true", str(driver)],
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        (dest / output).write_text(proc.stdout, encoding="utf-8")
        review.need(not proc.returncode and not re.search(r"warning:|error:|sorryAx", proc.stdout),
                    f"Failed {driver}. See {dest / output}\n{proc.stdout[-1200:]}")
        return proc.stdout

    with tempfile.TemporaryDirectory() as tmp:
        driver = Path(tmp) / "Inspect.lean"
        prelude = "import FermionGeometry\n"
        driver.write_text(prelude + "import Lean\ndef reviewModules : Array String := #" +
                          json.dumps(modules) + "\n" + review.read(TEMPLATE), encoding="utf-8")
        data = run(driver, "inventory.txt")
        seen = re.findall(r"^module (\S+) \d+$", data, re.M)
        review.need(sorted(modules) == sorted(seen), "Missing module in Lean inventory")
        print(data.strip().splitlines()[-1])
        code = prelude + "".join(f"#check {n}\n#print axioms {n}\n" for n in names)
        driver.write_text(code, encoding="utf-8")
        types = run(driver, "types.txt")
        review.need(review.validate(code, types, 504) == names, "Unexpected axiom query order")
        for name in names:
            review.need(re.search(r"^" + re.escape(name) + r"(?=\s|\.\{|$)", types, re.M),
                        f"Missing type for {name}")
    run(STATEMENTS, "statements.txt")
    print("Checked all 504 named types and axiom lists, plus the selected definitions.")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("Run python3 -B verification/geometry/check.py OUTPUT_DIRECTORY")
    main(Path(sys.argv[1]).resolve())
