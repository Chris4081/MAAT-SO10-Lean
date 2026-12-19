"""Exploratory test of the Cayley threshold. This program supplies no Lean premise.
The first 300 exploratory starts and a constrained profile motivated the design.
All 210 coordinates and the radius are free throughout the final minimizations.
Use Python 3, NumPy and SciPy. Run times and last digits depend on BLAS.
"""

import os
from itertools import combinations as choose

# Set numerical thread counts before importing the array libraries.

for key in (
    "OPENBLAS_NUM_THREADS",
    "VECLIB_MAXIMUM_THREADS",
    "OMP_NUM_THREADS",
    "MKL_NUM_THREADS",
):
    os.environ[key] = "1"
import numpy as np  # noqa: E402
from scipy.optimize import minimize  # noqa: E402

axes = range(1, 11)
pairs = list(choose(axes, 2))
basis = list(choose(axes, 4))
E = np.eye(210)


def unit(word):
    return E[basis.index(tuple(map(int, word)))]


e = unit("1234")
phi = sum(
    sign * unit(word)
    for sign, words in [
        (1, "1234 1256 1278 1357 2468 3456 3478 5678"),
        (-1, "1368 1458 1467 2358 2367 2457"),
    ]
    for word in words.split()
)
row_indices = []
col_indices = []
signs = []
for s in basis:
    for j in choose(s, 2):
        k = tuple(sorted(set(s) - set(j)))
        row_indices.append(pairs.index(j))
        col_indices.append(pairs.index(k))
        signs.append((-1) ** sum(x > y for x in j for y in k))
row_indices = np.array(row_indices)
col_indices = np.array(col_indices)
signs = np.array(signs).reshape(210, -1)


def inv(x):
    Q = np.zeros((45, 45))
    Q[row_indices, col_indices] = (x[:, None] * signs).ravel()
    q = Q @ Q
    n = x @ x
    c = (q * Q).sum()
    p = 6 * n * n - (q * q).sum()
    dc = 3 * (q[row_indices, col_indices].reshape(210, -1) * signs).sum(1)
    dp = 24 * n * x - 4 * (
        (q @ Q)[row_indices, col_indices].reshape(210, -1) * signs
    ).sum(1)
    return n, p, c, dp, dc


a, b = 0.08355109347883612, 0.14786264428575807


def energy(x, k):
    n, p, c, dp, dc = inv(x)
    u = 9 * k / (8 * (36 + k * n))
    return 3 * (n - 1) ** 2 + a * p + b * c + u * c * c, 2 * (
        6 * (n - 1) - u * k * c * c / (36 + k * n)
    ) * x + a * dp + (b + 2 * u * c) * dc


def threshold(x):
    n, p, c, dp, dc = inv(x)
    v = 3 * (n - 1) ** 2 + a * p + b * c
    return -288 * v / (9 * c * c + 8 * n * v)


seed = 19310841
k = 0.7645372995799424
t = 0.25808139045131233
rng = np.random.default_rng(seed)


def normalized(x):
    return x / np.linalg.norm(x)


def starts():
    forms = []
    for m in (3, 4, 5):
        h = sum(
            E[basis.index((2 * i + 1, 2 * i + 2, 2 * j + 1, 2 * j + 2))]
            for i, j in choose(range(m), 2)
        )
        forms.append(normalized(-h))
    for j in range(160):
        z = normalized(rng.standard_normal(210))
        eps = [0.0001, 0.01, 0.15, 0.4, 0.9][j % 5]
        yield "dense", z
        yield "near simple", e + eps * z
        yield "near Cayley", -normalized(phi) + eps * z
        yield "Kahler 6/8/10", forms[j % 3] + eps * z
        yield "Cayley signs", np.sign(z) * phi + 0.001 * z
        yield (
            "sparse",
            rng.standard_normal(210) * (np.abs(z) >= np.sort(abs(z))[-(2 + j % 18)])
            + 0.001 * z,
        )
        mask = np.array([max(word) <= 8 + (j % 2) for word in basis])
        yield "support 8/9", z * mask + 0.01 * z
        yield "simple+Cayley", e * (j - 80) / 40 - normalized(phi) + 0.01 * z
        yield (
            "shifted coordinates",
            -normalized(phi) + eps * normalized(np.roll(phi, j % 209 + 1)) + 0.01 * z,
        )


def numeric_hessian(x):
    def diff(d, h):
        return (energy(x + h * d, k)[1] - energy(x - h * d, k)[1]) / (2 * h)

    H = np.array([(4 * diff(d, 1e-5) - diff(d, 2e-5)) / 3 for d in E])
    assert np.max(abs(H - H.T)) < 1e-7
    return np.linalg.eigvalsh((H + H.T) / 2)


def run():
    assert np.allclose(inv(phi)[:3], [14, 588, 168])
    xc = -t * phi
    print("seed", seed, "k", k)
    ev = numeric_hessian(xc)
    print("Hessian eigenvalues and multiplicities at the Cayley point")
    for eig, count in zip(*np.unique(ev.round(6), return_counts=True)):
        print(f"{eig: .6f}  {count}")
    print("Gradient norm there", np.linalg.norm(energy(xc, k)[1]))
    check = np.random.default_rng(433)
    err = 0
    for _ in range(32):
        x = normalized(check.normal(size=210))
        d = normalized(check.normal(size=210))
        h = 1e-5
        diff = (energy(x + h * d, k)[0] - energy(x - h * d, k)[0]) / (2 * h)
        err = max(err, abs(diff - d @ energy(x, k)[1]))
    print("Largest gradient discrepancy", err)
    assert err < 1e-8
    groups = {}
    revisit = []
    bad = 0
    for tag, x in starts():
        r = rng.uniform(0.85, 1.15)
        result = minimize(
            lambda x: energy(x, k),
            normalized(x) * r,
            method="L-BFGS-B",
            jac=True,
            options={"ftol": 1e-15, "gtol": 1e-10, "maxiter": 600},
        )
        assert np.isfinite(result.fun) and np.isfinite(result.x).all()
        n, p, c, *_ = inv(result.x)
        row = groups.setdefault(tag, [0, 0, 0, 0, 0, 100.0, 0.0])
        prev = row[4]
        row[0] += 1
        row[1] += int(not result.success)
        if max(abs(n - 14 * t * t), abs(p - 588 * t**4), abs(c + 168 * t**3)) < 1e-5:
            row[2] += 1
        elif max(abs(n - 1), abs(p), abs(c)) < 1e-5:
            row[3] += 1
        else:
            row[4] += 1
        if not result.success or row[4] != prev:
            revisit.append(result.x.copy())
        row[5] = min(result.fun, row[5])
        if abs(c) > 0.05:
            row[6] = max(row[6], threshold(result.x))
        if result.fun < -1e-9:
            bad += 1
            if bad == 1:
                print("First candidate", tag, result.fun, result.x.tolist())
    print(
        "Family / starts / solver flags / Cayley-like N,P,C / simple-like / other / min W / max ratio (|C|>.05)"
    )
    for tag, row in groups.items():
        print(tag, *row[:5], f"{row[5]:.3g}", f"{row[6]:.14g}")
    print("Candidates with W < -1e-9:", bad)
    # Post-hoc diagnostic only. Keep the primary results and all solver flags.
    test = np.random.default_rng(9214)
    other = flags = bad = 0
    values = []
    for x in revisit:
        for step in (0.0, 0.005, 0.08):
            y = x + step * normalized(test.normal(size=210))
            ans = minimize(
                lambda x: energy(x, k),
                y,
                method="BFGS",
                jac=True,
                options={"gtol": 1e-8, "maxiter": 600},
            )
            assert np.isfinite(ans.fun) and np.isfinite(ans.x).all()
            n, p, c, *_ = inv(ans.x)
            flags += int(not ans.success)
            if (
                min(
                    max(abs(n - 14 * t * t), abs(p - 588 * t**4), abs(c + 168 * t**3)),
                    max(abs(n - 1), abs(p), abs(c)),
                )
                >= 1e-5
            ):
                other += 1
                values.append(ans.fun)
            if ans.fun < -1e-9:
                bad += 1
                if bad == 1:
                    print("Follow-up candidate", ans.fun, ans.x.tolist())
    print(
        "Follow-up visits / BFGS runs / flags / other / lower:",
        len(revisit),
        len(revisit) * 3,
        flags,
        other,
        bad,
    )
    if values:
        print("Other energies", min(values), max(values))
    print("This finite search cannot decide global optimality or orbit equivalence.")


if __name__ == "__main__":
    run()
