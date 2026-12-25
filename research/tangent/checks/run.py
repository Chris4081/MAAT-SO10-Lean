"""Reproduce the external checks of the four-fermion tangent supplement."""

import argparse
import os
import subprocess
import sys
from pathlib import Path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--exact", action="store_true", help="run only the exact checks (SymPy)"
    )
    args = parser.parse_args()
    if not __debug__:
        parser.error("Use a Python interpreter with assertions enabled.")
    here = Path(__file__).resolve().parent
    tests = ["tables", "entries", "curve", "inertia"]
    if not args.exact:
        tests += ["tangent", "saddle"]
    env = os.environ.copy()
    for setting in (
        "OPENBLAS_NUM_THREADS",
        "MKL_NUM_THREADS",
        "OMP_NUM_THREADS",
        "VECLIB_MAXIMUM_THREADS",
    ):
        env[setting] = "1"
    for test in tests:
        print(f"\n--- {test}.py ---", flush=True)
        subprocess.run(
            [sys.executable, "-B", str(here / (test + ".py"))], env=env, check=True
        )
    print(f"\nAll {len(tests)} external checks passed.")


if __name__ == "__main__":
    main()
