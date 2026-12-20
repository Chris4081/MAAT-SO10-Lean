"""Reproduce the free-L and crossing certificates, interval tests and matrices in a temporary directory."""

import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

import numpy as np


SOURCE = Path(__file__).resolve().parent / "SymCheck"
GENERATED = ("Crossing", "Polynomial", "Inverse", "Lift", "PairModel", "LocalData")
BLOCKS = {
    "minus_real": (169, 38),
    "minus_imag": (167, 43),
    "plus_real": (171, 36),
    "plus_imag": (169, 41),
}


def verify_matrices(work):
    for name, (negative, flat) in BLOCKS.items():
        path = Path("matrices") / (name + ".npz")
        with (
            np.load(SOURCE / path, allow_pickle=False) as reference,
            np.load(work / path, allow_pickle=False) as rebuilt,
        ):
            if set(reference.files) != set(rebuilt.files):
                raise ValueError(f"{name}: matrix inventory mismatch")
            for key in ("basis", "H", "HL", "G", "x", "mult", "eig"):
                np.testing.assert_allclose(
                    reference[key],
                    rebuilt[key],
                    rtol=1e-10,
                    atol=1e-10,
                    equal_nan=False,
                )
            h = rebuilt["H"]
            if h.shape != (210, 210):
                raise ValueError(f"{name}: incorrect dimension")
            np.testing.assert_allclose(h.T, h, atol=1e-12, equal_nan=False)
            eig = rebuilt["eig"]
            # The interval pivots are tested in field.py. This is a separate
            # regression check on the rounded tangent spectra in the archive.
            signature = (
                np.sum(eig < -1e-7),
                np.sum(abs(eig) <= 1e-7),
                np.sum(eig > 1e-7),
            )
            if signature != (negative, flat, 0) or len(eig) != negative + flat:
                raise ValueError(f"{name}: unexpected inertia {signature}")
            print(f"{name}: {negative} negative, {flat} zero, 0 positive")


def main():
    if not __debug__ or os.environ.get("PYTHONOPTIMIZE"):
        raise SystemExit("Run without -O and with PYTHONOPTIMIZE unset.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--search",
        action="store_true",
        help="also repeat the exploratory multistart search",
    )
    args = parser.parse_args()
    subprocess.run(
        [sys.executable, "-B", SOURCE.parent / "FreeL" / "reproduce.py", "--hessian"],
        check=True,
    )
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        for path in SOURCE.glob("*.py"):
            shutil.copyfile(path, work / path.name)
        env = dict(
            os.environ,
            OPENBLAS_NUM_THREADS="1",
            OMP_NUM_THREADS="1",
            MKL_NUM_THREADS="1",
            VECLIB_MAXIMUM_THREADS="1",
        )

        def run(module):
            print(f"Running {module}.py", flush=True)
            subprocess.run(
                [sys.executable, "-B", module + ".py"], cwd=work, env=env, check=True
            )

        for module in ("root", "emit", "lift", "pairmodel", "localdata"):
            run(module)
        for name in ["cert.json", *(s + ".lean" for s in GENERATED)]:
            if (work / name).read_bytes() != (SOURCE / name).read_bytes():
                raise ValueError(f"{name} differs from its generated version")
        print("Exact certificate and six generated Lean files match.")
        shutil.copyfile(SOURCE / "other.json", work / "other.json")
        for module in ("extra", "field", "probe"):
            run(module)
        verify_matrices(work)
        if args.search:
            run("search")
            run("extra")
        print("Reproduction passed. No tracked files were written.")


if __name__ == "__main__":
    main()
