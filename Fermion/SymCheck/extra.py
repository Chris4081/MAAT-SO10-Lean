"""Certify additional stationary saddles at every L in a narrow interval.
No use of the derivative code of search.py."""

import json
from pathlib import Path
from root import E, cert
from itertools import combinations as C
from mpmath import mp
import sympy as sp
from field import Interval, zero, inertia

here = Path(__file__).parent
base = json.loads((here / "cert.json").read_text())
mp.dps = 75
s = base["scale"]
t = base["inverse_scale"]
r = 10**14
lc = base["center"][-1]
v = sp.symbols("y0:13")
e = dict(zip(E, v))
a, b, c = v[-3:]
d = [sum(y * y for ij, y in e.items() if i in ij) for i in range(5)]
W = sum(
    (e[i, j] * e[k, last] + e[i, k] * e[j, last] + e[i, last] * e[j, k]) ** 2
    for i, j, k, last in C(range(5), 4)
)
N = sum(y * y for y in e.values())
Q = sum(t * t for t in d)
L = d[0] + d[1]
obj = W - a * N - b * Q / 2 - c * L
F = sp.Matrix(
    [sp.diff(obj, x) / 2 for x in v[:10]]
    + [N - 1, 27 * Q - 28, 2 * L - sp.Rational(lc, s)]
)
J = F.jacobian(v)
f = sp.lambdify([v], F, "mpmath", cse=True)
j = sp.lambdify([v], J, "mpmath", cse=True)


def terms(p):
    for m, c in sp.Poly(p, *v).terms():
        ids = [i for i, power in enumerate(m) for _ in range(power)]
        if not ids and not c.is_Integer:
            assert c == -sp.Rational(lc, s)
            yield [-1, 14, 13, 13, 13]
        else:
            assert c.is_Integer
            yield [int(c)] + ids + [13] * (4 - len(ids))


def interval(p, y):
    tot = zero
    for m, c in sp.Poly(p, *v).terms():
        term = Interval(int(c.p)) / int(c.q)
        for i, k in enumerate(m):
            for _ in range(k):
                term = term * y[i]
        tot += term
    return tot


def prove(seed):
    y = mp.matrix(seed)
    for it in range(7):
        y -= mp.lu_solve(j(list(y)), f(list(y)))
    assert mp.norm(f(list(y))) < 1e-65
    A = (j(list(y))) ** -1
    ai = [[int(mp.nint(p * t)) for p in row] for row in A.tolist()]
    x = [int(mp.nint(p * s)) for p in y] + [s, lc]
    q = t * s**3
    val = []
    jac = []
    tail = []
    for p in F:
        z = err = 0
        g = [0] * 15
        for coef, *ids in terms(p):
            z += coef * mp_int_prod(x[i] for i in ids)
            for k, idx in enumerate(ids):
                g[idx] += coef * mp_int_prod(x[i] for j, i in enumerate(ids) if j != k)
            err += abs(coef) * (
                2 * 6 * 16 * s * s * r + 3 * 4 * 4 * s * r * r + 4 * r**3
            )
        val.append(z)
        jac.append(g)
        tail.append(err)
    assert max(map(abs, x)) <= 4 * s and 0 < r <= s
    for i, arow in enumerate(ai):
        z = (
            abs(sum(a * v for a, v in zip(arow, val)))
            + abs(arow[-1]) * base["radius"] * s**3
        )
        w = sum(
            abs(q * (i == k) - sum(a * g[k] for a, g in zip(arow, jac)))
            for k in range(13)
        )
        w += sum(abs(a) * p for a, p in zip(arow, tail))
        assert 100 * w < q and 100 * z < q * r
    yi = [Interval(n - r, n + r) for n in x[:13]]
    deg = [interval(p, yi) for p in d]
    assert min(p.lo for p in yi[:10]) > 0 and min(p.lo for p in deg[:2]) > max(
        p.hi for p in deg[2:]
    )
    # symmetric bordered Hessian, bottom 3 rows normalised to match top right
    mat = [[interval(p, yi) for p in row] for row in J.tolist()]
    for i in range(10, 13):
        for k in range(10):
            mat[i][k] = mat[k][i]
    signs = inertia(mat)
    purity = (4 * interval(W, yi) + Interval(58) / 27) / 36
    print(
        "certified p2",
        purity,
        "degrees",
        deg,
        "tangent - +",
        signs.count(-1) - 3,
        signs.count(1) - 3,
    )
    return signs.count(1) - 3


def mp_int_prod(g):
    import math

    return math.prod(g)


if __name__ == "__main__":
    cert(base)
    hits = [prove(seed) for seed in json.loads((here / "other.json").read_text())]
    assert hits.count(1) >= 1 and hits.count(2) >= 2
