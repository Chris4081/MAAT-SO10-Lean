"""Verify the free-L certificate and regenerate the algebraic proofs in isolation."""

import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

SOURCE = Path(__file__).resolve().parent
GENERATED = {
    "Invariant",
    "Shared",
    "Linear0",
    "Linear1",
    "Squares0",
    "Squares1",
    "Squares2",
    "Squares3",
    "Sharp",
    "Differential",
    "Path",
}


def main():
    if not __debug__ or os.environ.get("PYTHONOPTIMIZE"):
        raise SystemExit("Run without -O and with PYTHONOPTIMIZE unset.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--hessian",
        action="store_true",
        help="also check the tangent Hessian with SymPy",
    )
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        for path in [SOURCE / "sharp.json", *SOURCE.glob("*.py")]:
            shutil.copyfile(path, work / path.name)

        def run(script):
            return subprocess.check_output([sys.executable, "-B", script], cwd=work)

        for check in ("check.py", "fock.py"):
            print(run(check).decode(), end="")
        if (
            run("certificate.py").decode().splitlines()
            != (SOURCE / "squares.txt").read_text().splitlines()
        ):
            raise ValueError("The readable certificate differs from sharp.json.")
        for generator in ("make.py", "make_path.py", "make_diff.py"):
            run(generator)
        if {path.stem for path in work.glob("*.lean")} != GENERATED:
            raise ValueError("The set of generated Lean files has changed.")
        for name in sorted(GENERATED):
            filename = name + ".lean"
            if (work / filename).read_bytes() != (SOURCE / filename).read_bytes():
                raise ValueError(f"{filename} differs from its generated version")
        print(
            f"Verified the readable certificate and {len(GENERATED)} generated Lean files."
        )
        if args.hessian:
            print(run("hessian.py").decode(), end="")


if __name__ == "__main__":
    main()
