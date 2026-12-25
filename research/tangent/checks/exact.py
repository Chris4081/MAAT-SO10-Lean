"""Direct component audit by signed masks and contraction, with a second
construction of the orbit term from the Lean file. Uses rational arithmetic and reads the coefficient data only."""

import collections
import json
import re
from itertools import combinations as choose
from pathlib import Path

import sympy as sp

import blades as A
from blades import bits, combine, dot, edge, flow, masks, transitions, wedge

if not __debug__:
    raise RuntimeError("Enable assertions")
A.zero = 0
X = {edge(i, j): 3 if j == 1 else 1 for i, j in choose(range(5), 2)}
T = transitions(X, X)
Y = wedge(X, X)
n = dot(X, X)
wt = {a: sum(T[i, i] for i in bits(a)) for a in masks}
assert n == 18 and dot(T, T) * 27 == 56 * n * n and dot(Y, Y) * 27 == 31 * n * n
E = [{a: 1} for a in masks]
Z = [wedge(X, e) for e in E]
assert all(
    9 * dot(Y, z) + (9 * wt[a] - 29 * n) * X.get(a, 0) == 0 for a, z in zip(masks, Z)
)
HERE = Path(__file__).resolve().parent
cert = json.loads((HERE / "squares.json").read_text(encoding="utf-8"))
assert len(cert) == 122 and sum(len(block["pivots"]) for block in cert) == 265
assert all(block["sign"] in [1, -1] for block in cert)
gram = (
    (HERE.parent / "Connect/Gram.lean")
    .read_text(encoding="utf-8")
    .split("-- BEGIN WEIGHTS\n")[1]
    .split("-- END WEIGHTS")[0]
)
rows = re.findall(r"\(([0-9/]+), \[(.*?)\]\)", gram)
assert len(rows) == 69


def column(x):
    return sp.SparseMatrix(210, 1, {(masks.index(a), 0): u for a, u in x.items()})


def orbit(im, i, j):
    if i == j:
        return column({a: 2 * b for a, b in X.items() if a >> j & 1})
    return column(flow(X, i, j, im))


eigen = collections.Counter()
raw = {}
for s in (1, -1):
    im = s < 0
    C = [combine(transitions(u, X), transitions(X, u), s) for u in E]

    def Kij(i, j):
        a, b = masks[i], masks[j]
        return (
            int(i == j) * (58 * n - 18 * wt[a])
            + 116 * X.get(a, 0) * X.get(b, 0) * (not im)
            - 36 * dot(Z[i], Z[j])
            - 18 * s * dot(Y, wedge(E[i], E[j]))
            - 9 * dot(C[i], C[j])
        )

    K = sp.SparseMatrix(210, 210, lambda i, j: Kij(int(i), int(j))) / n
    assert K == K.T
    V = sp.SparseMatrix.hstack(
        *(orbit(im, i, j) for i in range(10) for j in range(i if im else i + 1, 10))
    )
    vec = []
    Pi = sp.SparseMatrix.zeros(210)
    for wt0, terms in rows:
        toks = re.findall(r"\((-?\d+), (true|false), (\d+), (\d+)\)", terms)
        if (toks[0][1] == "true") != im:
            continue
        v = sp.SparseMatrix.zeros(210, 1)
        for a, b, i, j in toks:
            assert (b == "true") == im
            v += int(a) * orbit(im, int(i), int(j))
        assert sp.Rational(wt0) * v.dot(v) == 12 * n
        assert all(not w.dot(v) for w in vec)
        Pi += v * v.T / v.dot(v)
        vec.append(v)
    assert Pi * V == V and K * V == sp.zeros(210, V.cols)
    xx = column(X)
    g = column({a: (wt[a] - sp.Rational(56 * n, 27)) * v for a, v in X.items()})
    assert g.dot(xx) == 0 and g.dot(g) * 729 == 320 * n**3
    Id = sp.SparseMatrix.eye(210)
    N = sp.SparseMatrix.zeros(210) if im else g * g.T / g.dot(g)
    Rad = sp.SparseMatrix.zeros(210) if im else xx * xx.T / n
    assert (Pi + Rad + N) ** 2 == Pi + Rad + N and K * Rad == sp.zeros(210)
    G = K - 16 * (Id - Pi - Rad) + 180 * N
    A1sq = sp.Rational(16, n**3) * g * g.T if not im else sp.zeros(210)
    assert G == K - 16 * (Id - Rad) + 16 * Pi + sp.Rational(6561, 256) * A1sq
    raw[s] = G
    subset = [d for d in cert if d["sign"] == s]
    assert sorted(i for d in subset for i in d["indices"]) == list(range(210))
    P = Id - Pi - Rad - N
    H = P * K * P
    rebuilt = sp.SparseMatrix.zeros(210)
    modes = []
    for d in subset:
        ids = d["indices"]
        r = len(ids)
        S = sp.zeros(r)
        for a, v in d["pivots"]:
            w = sp.Matrix(list(map(sp.Rational, v)))
            b = sp.Rational(a)
            assert b > 0
            S += b * w * w.T
        assert G.extract(ids, ids) == S
        for i, row in enumerate(ids):
            for j, col in enumerate(ids):
                rebuilt[row, col] = S[i, j]
        assert all(not H[i, j] for i in ids for j in range(210) if j not in ids)
        M = H.extract(ids, ids)
        eigen.update(M.eigenvals())
        for w in (M - 16 * sp.eye(r)).nullspace():
            modes.append([(i, y) for i, y in zip(ids, w) if y])
    assert G == rebuilt
    wit = min(modes, key=len)
    w = column({masks[i]: v for i, v in wit})
    assert P * w == w and H * w == 16 * w and (K * w).dot(w) == 16 * w.dot(w)
    explicit = column({masks[35]: s, masks[111]: 1})
    assert P * explicit == explicit and H * explicit == 16 * explicit
    print(
        "channel",
        s,
        "axes 210, generators",
        V.cols,
        "rank",
        len(vec),
        "G matches on all 44100 entries. Curvature 16:",
        wit,
    )
    print(
        "indices",
        [(tuple(j for j in range(10) if masks[i] >> j & 1), str(y)) for i, y in wit],
    )
    assert (G - sp.eye(210) / 1000000).multiply(w).dot(w) < 0
    assert (G - N) * g != G * g or im
assert eigen == {0: 71, 16: 84, sp.Rational(92, 5): 1, 28: 99, 36: 108, 40: 57}
print("compressed on 420 axes including 71 removed zeros", eigen)
print(
    "Exact two channels plus zero mixed entries by real conjugation. No diagonal frame assumption for perturbations."
)
