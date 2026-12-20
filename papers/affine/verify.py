"""Reproduce the exact numerical checks and the original Lean audit for paper I."""
import argparse
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
LOG = REPO / "logs"
ENV = dict(os.environ, MAAT_REPO=str(REPO), OMP_NUM_THREADS="1",
           VECLIB_MAXIMUM_THREADS="1", OPENBLAS_NUM_THREADS="1")


def reference(name):
    return (LOG / ("affine-" + name + ".txt")).read_text(encoding="utf-8")


def compare(text, name):
    lines = "\n".join(line.rstrip() for line in text.rstrip().splitlines()) + "\n"
    if lines != reference(name):
        raise SystemExit("Difference in " + name + "\n" + text)
    print("Matched reference for", name)


def audit(text):
    expected = re.findall(r"^#print axioms (\S+)$", (HERE/"Audit.lean").read_text(), re.M)
    found = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", text)
    assert len(set(expected)) == 16 and expected == [name for name, _ in found]
    for name, deps in found:
        assert set(re.split(r",\s*", deps)) <= {"Classical.choice", "propext", "Quot.sound"}, name


def main():
    if not __debug__:
        raise SystemExit("Enable assertions for this test.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true", help="rerun 16 queries in the built checkout")
    parser.add_argument("--figure", action="store_true", help="regenerate the vector figure with ReportLab")
    parser.add_argument("--search", action="store_true", help="also repeat exploratory numerical tests")
    args = parser.parse_args()
    audit(reference("audit"))
    print("Verified saved dependencies for the 16 original queries.")
    for name, cmd in [("example", ["check_example.py"]), ("witness", ["test_state.py","example.csv"]),
                      ("appendix", ["check_appendix.py"]), ("hessian", ["tools/hessian.py"]),
                      ("refinement", ["refinement.py"])]:
        compare(subprocess.check_output([sys.executable, "-B", *cmd], cwd=HERE,
                                        env=ENV, encoding="utf-8"), name)
    if args.figure:
        with tempfile.TemporaryDirectory() as work:
            subprocess.run([sys.executable, "-B", str(HERE/"plot.py")], cwd=work, check=True)
            assert (Path(work)/"pairs.pdf").read_bytes() == (HERE/"pairs.pdf").read_bytes()
            print("Figure 1 matches the original vector file.")
    if args.search:
        for script in ["Coupled/check.py","Coupled/states.py"]:
            subprocess.run([sys.executable, "-B", script], cwd=HERE, env=ENV, check=True)
    if args.lean:
        text = subprocess.check_output(["lake", "env", "lean", "papers/affine/Audit.lean"],
                                       cwd=REPO, env=ENV, encoding="utf-8")
        audit(text)
        compare(text, "audit")


if __name__ == "__main__":
    main()
