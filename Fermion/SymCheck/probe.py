"""Finite difference test against BOTH reduced density matrices, with moving spectral projector."""

import numpy as np
from itertools import combinations as C
from pathlib import Path

base = Path(__file__).parent
D = {k: list(C(range(10), k)) for k in (1, 2, 3, 4)}


def lookup(k):
    s = np.zeros((len(D[k]), len(D[4 - k])), dtype=int)
    ix = s.copy()
    for i, a in enumerate(D[k]):
        for j, b in enumerate(D[4 - k]):
            if set(a) & set(b):
                continue
            s[i, j] = (-1) ** sum(u > v for u in a for v in b)
            ix[i, j] = D[4].index(tuple(sorted(a + b)))
    return s, ix


a, i = lookup(1)
b, j = lookup(2)


def measures(x):
    Y = a * x[i]
    Q = b * x[j]
    T = Y @ Y.conj().T
    return np.array(
        [
            np.vdot(x, x).real,
            np.vdot(T, T).real,
            np.linalg.eigvalsh(T)[-4:].sum(),
            np.linalg.norm(Q @ Q.conj().T) ** 2,
        ]
    )


def objective(z, mu):
    n, s, _occupation, q = z
    return 2 * n * n - 2 * s + q - mu @ z[:3]


rng = np.random.default_rng(99812)
for name in ["minus", "plus"]:
    A, B = [
        np.load(base / "matrices" / (name + "_" + r + ".npz")) for r in ["real", "imag"]
    ]
    x = A["x"]
    G = A["G"]
    mu = A["mult"]
    assert np.array_equal(A["basis"], D[4])
    z = measures(x)
    f = objective(z, mu)
    print(name, "N, p1, L, p2", z / [1, 16, 1, 36])
    assert (
        np.max(abs(z - [1, 56 / 27, 2.562045564859208, 36 * 0.08879461406121816]))
        < 1e-13
    )
    lift = G.T @ np.linalg.inv(G @ G.T)
    worst = np.zeros(3)
    fall = []
    for k in range(60):
        d = rng.standard_normal(210) + 1j * rng.standard_normal(210)
        if k % 3 == 0:
            d = d.real
        if k % 3 == 1:
            d = 1j * d.imag
        d -= lift @ (G @ d.real)
        d /= np.linalg.norm(d)
        exact = np.array(
            [d.real @ A[r] @ d.real + d.imag @ B[r] @ d.imag for r in ["H", "HL"]]
        )

        def pair(t):
            r = measures(x + t * d)
            u = measures(x - t * d)
            return (
                np.array(
                    [
                        objective(r, mu) + objective(u, mu) - 2 * f,
                        r[2] + u[2] - 2 * z[2],
                    ]
                )
                / t**2
            )

        h = 0.001
        check = (4 * pair(h) - pair(2 * h)) / 3
        v = x + h * d
        for _ in range(5):
            v -= lift @ (measures(v)[:3] - z[:3])
        res = measures(v)
        assert res[3] < z[3]
        fall.append((z[3] - res[3]) / 36)
        worst = np.maximum(worst, [*abs(check - exact), max(abs(res[:3] - z[:3]))])
    print("60 probes. H, HL, constraint errors", worst, "least p2 drop", min(fall))
    assert max(worst[:2]) < 2e-6 and worst[2] < 1e-13
