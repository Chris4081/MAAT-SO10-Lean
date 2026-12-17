"""Verify one audit result per requested declaration. Reject unexpected assumptions."""
import pathlib
import re
root = pathlib.Path(__file__).resolve().parents[1]
want = re.findall(r"^#print axioms (.+)$", (root/"tools/Audit.lean").read_text(), re.M)
log = (root/"logs/axioms.txt").read_text()
seen = []
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name,body in re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",log):
    deps = {a.strip() for a in body.split(",") if a.strip()}
    if not deps <= allowed:
        raise SystemExit(f"Unexpected dependencies for {name} {deps-allowed}")
    seen.append(name)
if not want or sorted(want) != sorted(seen) or len(set(want)) != len(want):
    raise SystemExit(f"Audit mismatch. Requested {len(want)}, received {len(seen)}\n"+log[-800:])
print(f"Verified {len(want)} dependency lists. See logs/statements.txt for checked types.")
