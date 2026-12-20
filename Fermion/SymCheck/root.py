"""Stationarity in amplitudes. Reconstruct the centre and certify with integer arithmetic."""

from itertools import combinations as C
from pathlib import Path
import sympy as sp
from mpmath import mp
import json

E = list(C(range(5), 2))
lab = [[0, 1, 2, 2, 3, 4, 4, 5, 5, 6], [0, 1, 2, 2, 1, 2, 2, 3, 3, 4]]


def model():
    v = sp.symbols("y0:19")
    L = v[-1]
    F = []
    ws = []
    states = []
    for labels, start in zip(lab, [0, 10]):
        k = max(labels) + 1
        e = dict(zip(E, [v[start + last] for last in labels]))
        a, b, c = v[start + k : start + k + 3]
        d = [sum(y * y for ij, y in e.items() if i in ij) for i in range(5)]
        W = sum(
            (e[i, j] * e[k, last] + e[i, k] * e[j, last] + e[i, last] * e[j, k]) ** 2
            for i, j, k, last in C(range(5), 4)
        )
        N = sum(y * y for y in e.values())
        S = sum(t * t for t in d)
        top = d[0] + d[1]
        q = W - a * N - b * S / 2 - c * top
        F.extend(sp.diff(q, v[start + i]) / (2 * labels.count(i)) for i in range(k))
        F.extend([N - 1, 27 * S - 28, 2 * top - L])
        ws.append(W)
        states.append((e, d, a, b, c))
    F.append(ws[0] - ws[1])
    return v, sp.Matrix([sp.expand(f) for f in F]), states


def dense(p, n):
    # Already scaled to homogeneous degree 4 with constant coordinate n.
    terms = []
    for m, c in sp.Poly(p, *V).terms():
        assert c.is_Integer
        ids = [i for i, power in enumerate(m) for _ in range(power)]
        assert len(ids) <= 4
        terms.append([int(c)] + ids + [n] * (4 - len(ids)))
    return terms


def cert(data, verbose=True):
    s, r, t = data["scale"], data["radius"], data["inverse_scale"]
    x = data["center"] + [s]
    A = data["inverse"]
    n = len(A)
    fj = []
    jac = []
    tail = []
    for f in data["polys"]:
        val = err = 0
        row = [0] * (n + 1)
        for coeff, i, j, k, last in f:
            a, b, c, d = x[i], x[j], x[k], x[last]
            val += coeff * a * b * c * d
            row[i] += coeff * b * c * d
            row[j] += coeff * a * c * d
            row[k] += coeff * a * b * d
            row[last] += coeff * a * b * c
            # sum of derivatives of all terms of order >=2 in the centred expansion
            assert max(abs(a), abs(b), abs(c), abs(d)) <= 4 * s and 0 < r <= s
            err += abs(coeff) * (
                2 * 6 * 16 * s * s * r + 3 * 4 * 4 * s * r * r + 4 * r**3
            )
        fj.append(val)
        jac.append(row)
        tail.append(err)
    q = t * s**3
    rates = []
    shifts = []
    for i, ai in enumerate(A):
        z = abs(sum(a * v for a, v in zip(ai, fj)))
        y = sum(
            abs(q * (i == j) - sum(a * g[j] for a, g in zip(ai, jac))) for j in range(n)
        )
        y += sum(abs(a) * p for a, p in zip(ai, tail))
        assert 100 * y < q and 100 * z < q * r
        rates.append(y / q)
        shifts.append(z / (q * r))
    # invertibility by ||I-A DF|| < 1
    if verbose:
        print(
            "integer certificate. contraction",
            max(rates),
            "shift/r",
            max(shifts),
            "box radius",
            r / s,
        )


def solve():
    global V
    V, P, states = model()
    mp.dps = 90
    f = sp.lambdify([V], P, "mpmath", cse=True)
    j = sp.lambdify([V], P.jacobian(V), "mpmath", cse=True)
    y = mp.matrix(
        [mp.sqrt(t) for t in [0.420, 0.215, 0.043, 0.055, 0.0424, 0.057, 0.025]]
        + [0, 0, 0]
        + [mp.sqrt(t) for t in [0.476, 0.016, 0.074, 0.018, 0.159]]
        + [0, 0, 0, 2.562]
    )
    for step in range(14):
        yy = list(y)
        g = f(yy)
        diff = mp.lu_solve(j(yy), -g)
        y += diff
        if mp.norm(diff) < 1e-74:
            break
    assert mp.norm(f(list(y))) < 1e-75
    s = 10**36
    t = 10**30
    r = 10**8
    inv = j(list(y)) ** -1
    data = dict(
        scale=s,
        inverse_scale=t,
        radius=r,
        center=[int(mp.nint(p * s)) for p in y],
        inverse=[[int(mp.nint(inv[i, k] * t)) for k in range(19)] for i in range(19)],
        polys=[dense(p, 19) for p in P],
    )
    cert(data)
    for i, p in enumerate(y):
        print(i, mp.nstr(p, 38))
    for k in [9, 17]:
        print("slope", mp.nstr(y[k] / 18, 29))
    Path(__file__).with_name("cert.json").write_text(json.dumps(data, indent=1) + "\n")


if __name__ == "__main__":
    solve()
