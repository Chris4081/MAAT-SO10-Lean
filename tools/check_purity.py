"""Audit the optional four-fermion Lean library, independently of the paper audit."""

import argparse
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
PACKAGE = ROOT / "Fermion"
ENTRY = PACKAGE / "FermionPurity.lean"
AUDIT = ROOT / "tools" / "PurityAudit.lean"
LOG = ROOT / "logs" / "purity-axioms.txt"
TYPES = ROOT / "tools" / "FreeLStatements.lean"
TYPE_LOG = ROOT / "logs" / "purity-free-types.txt"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = re.compile(
    r"\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|implemented_by)\b"
)


def declarations():
    modules = []
    queries = []
    for path in sorted(PACKAGE.rglob("*.lean")):
        code = path.read_text(encoding="utf-8")
        if FORBIDDEN.search(code):
            raise ValueError(f"Unexpected declaration or placeholder in {path.name}")
        if path == ENTRY:
            continue
        modules.append(".".join(path.relative_to(PACKAGE).with_suffix("").parts))
        for name in re.findall(r"^#print axioms (\S+)\s*$", code, re.M):
            # The six top-level source files query names inside their own namespace.
            if "." not in name:
                if path.parent != PACKAGE or f"namespace {path.stem}\n" not in code:
                    raise ValueError(f"Unresolved name {name} in {path.name}")
                name = path.stem + "." + name
            queries.append(name)
    imports = re.findall(r"^import (\S+)\s*$", ENTRY.read_text(), re.M)
    if not modules or sorted(imports) != sorted(modules):
        raise ValueError("The umbrella import does not match the source inventory.")
    if not queries or len(set(queries)) != len(queries):
        raise ValueError("Missing or repeated axiom queries.")
    return sorted(queries), len(modules)


def validate(text, expected):
    if re.search(r"error:|warning:|sorryAx", text):
        raise ValueError("Lean produced a diagnostic.")
    found = []
    pattern = (
        r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
    )
    for name, body in re.findall(pattern, text):
        found.append(name)
        extra = {a.strip() for a in body.split(",") if a.strip()} - ALLOWED
        if extra:
            raise ValueError(f"Unexpected axioms for {name}: {extra}")
    if sorted(found) != expected:
        raise ValueError(
            f"Expected {len(expected)} declarations, received {len(found)}."
        )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--live", action="store_true", help="build the library and run Lean"
    )
    args = parser.parse_args()
    names, count = declarations()
    expected = "import FermionPurity\n\n" + "".join(
        f"#print axioms {n}\n" for n in names
    )
    if expected != AUDIT.read_text():
        raise ValueError("PurityAudit.lean does not match the per-module queries.")
    validate(LOG.read_text(), names)
    extra = ROOT / "tools" / "Proof28Statements.lean"
    extra_log = (ROOT / "logs" / "purity-proof28-types.txt").read_text()
    extra_names = sorted(re.findall(r"^#print axioms (\S+)$",
                                    (PACKAGE / "Proof28" / "Audit.lean").read_text(), re.M))
    if (not extra_names or re.findall(r"^#check (\S+)$", extra.read_text(), re.M) != extra_names
            or re.findall(r"^((?:PairBox\.Free|MAAT\.Fock\.Cap\.AB)\.\w+)\b", extra_log, re.M) != extra_names):
        raise ValueError("The phase and spectrum statement inventory has changed.")
    free_names = [name for name in names if name.startswith("PairBox.Free.") and name not in extra_names]
    free_types = TYPE_LOG.read_text(encoding="utf-8")
    if (
        not free_names
        or re.findall(r"^#check (\S+)$", TYPES.read_text(), re.M) != free_names
        or re.findall(r"^(PairBox\.Free\.\w+)\b", free_types, re.M) != free_names
    ):
        raise ValueError("The free-occupation statement inventory has changed.")
    if args.live:
        subprocess.run(["lake", "build", "FermionPurity"], cwd=ROOT, check=True)
        result = subprocess.run(
            ["lake", "env", "lean", "tools/PurityAudit.lean"],
            cwd=ROOT,
            check=True,
            stdout=subprocess.PIPE,
            text=True,
        )
        validate(result.stdout, names)
        statements = subprocess.run(
            ["lake", "env", "lean", "tools/FreeLStatements.lean"],
            cwd=ROOT,
            check=True,
            stdout=subprocess.PIPE,
            text=True,
            encoding="utf-8",
        )
        if statements.stdout != free_types:
            raise ValueError("Live free-occupation statements differ from the log.")
        live_extra = subprocess.check_output(
            ["lake", "env", "lean", "tools/Proof28Statements.lean"], cwd=ROOT, encoding="utf-8"
        )
        if live_extra != extra_log:
            raise ValueError("Live phase and spectrum statements differ from the log.")
    print(f"Verified {len(extra_names)} phase and spectrum statement entries.")
    mode = "saved and live" if args.live else "saved"
    print(f"Verified {count} source modules and {len(names)} {mode} axiom reports.")
    print(f"Verified {len(free_names)} {mode} free-occupation statement entries.")


if __name__ == "__main__":
    main()
