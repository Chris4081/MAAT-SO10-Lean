"""Exploratory search for other branches. No completeness conclusion."""

import numpy as np
from itertools import combinations as C
from scipy.optimize import root
from scipy.linalg import null_space
from root import E
from pathlib import Path
import json

L = 2.562045564859208
B = np.array([[float(i in pair) for pair in E] for i in range(5)])
Q = np.zeros((5, 10, 10))
for i, j in C(range(10), 2):
    k = set(range(5)) - set(E[i]) - set(E[j])
    if len(k) == 1:
        missing = k.pop()
        Q[missing, i, j] = Q[missing, j, i] = 1
h = B[:2].sum(0)


def eval_branch(y, L=L):
    x = y[:10]
    a, b, c = y[10:]
    d = B @ (x * x)
    v = Q @ x
    z = v @ x / 2
    g = a + b * (d @ B) + c * h
    grad = z @ v - g * x
    constraints = np.array([x @ x - 1, (d @ d - 28 / 27) / 2, h @ (x * x) - L / 2])
    J = np.stack([x, x * (d @ B), x * h])
    H = (
        v.T @ v
        + np.einsum("k,kij->ij", z, Q)
        - np.diag(g)
        - 2 * b * ((B * x).T @ (B * x))
    )
    return (
        np.r_[grad, constraints],
        np.block([[H, -J.T], [2 * J, np.zeros((3, 3))]]),
        d,
        (4 * z @ z + 58 / 27) / 36,
    )


def solve(y, L):
    ans = root(lambda t: eval_branch(t, L)[:2], y, jac=True, tol=1e-11)
    y = ans.x
    F, M, d, p = eval_branch(y, L)
    if max(abs(F)) > 1e-9 or min(d[:2]) <= max(d[2:]) + 1e-7 or min(y[:10]) < 1e-6:
        return
    q = null_space(M[10:, :10])
    eig = np.linalg.eigvalsh(q.T @ M[:10, :10] @ q)
    return y, d, p, eig


def run():
    rng = np.random.default_rng(20261220)
    sol = {}
    for i in range(850):
        a = rng.exponential(1, size=10)
        a[0] += rng.uniform(2, 12)
        z = solve(
            np.r_[
                np.sqrt(a / a.sum()),
                rng.uniform(1, 3),
                rng.uniform(-3, -0.6),
                rng.uniform(-1, 1),
            ],
            L,
        )
        if z is None:
            continue
        y, d, p, eig = z
        if not min(abs(eig)) > 1e-6:
            continue
        key = (round(p, 10), tuple(np.round(np.sort(d), 8)))
        if key in sol:
            continue
        side = [solve(y, L + h) for h in [-0.0001, 0.0001]]
        if not all(side):
            continue
        print(
            "p2",
            p,
            "degrees",
            np.sort(d)[::-1],
            "positive",
            sum(eig > 0),
            "smallest abs",
            min(abs(eig)),
            "nearby",
            [u[2] for u in side],
        )
        sol[key] = y.tolist()
    (Path(__file__).parent / "other.json").write_text(
        json.dumps(list(sol.values()), indent=2) + "\n"
    )


if __name__ == "__main__":
    run()
