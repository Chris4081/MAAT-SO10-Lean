"""Full constrained second variation. Fixed point intervals, integer directed rounding."""

from pathlib import Path
import numpy as np
from itertools import combinations as C
from collections import defaultdict, Counter
import json
from root import cert, E, lab
from scipy.linalg import null_space, qr

base = Path(__file__).parent
data = json.loads((base / "cert.json").read_text())
S = data["scale"]
rad = data["radius"]


class Interval:
    """Closed intervals with integer endpoints in units of 1/S."""

    def __init__(self, lo, hi=None):
        self.lo, self.hi = (lo * S, lo * S) if hi is None else (lo, hi)
        assert type(self.lo) is int and type(self.hi) is int and self.lo <= self.hi

    def __add__(a, b):
        if type(b) is int:
            b = Interval(b)
        return Interval(a.lo + b.lo, a.hi + b.hi)

    __radd__ = __add__

    def __neg__(a):
        return Interval(-a.hi, -a.lo)

    def __sub__(a, b):
        return a + (-b)

    def __rsub__(a, b):
        return b + (-a)

    def __mul__(a, b):
        if type(b) is int:
            return (
                Interval(a.lo * b, a.hi * b) if b >= 0 else Interval(a.hi * b, a.lo * b)
            )
        p = [x * y for x in (a.lo, a.hi) for y in (b.lo, b.hi)]
        return Interval(min(p) // S, -((-max(p)) // S))

    __rmul__ = __mul__

    def __truediv__(a, b):
        if type(b) is int:
            b = Interval(b)
        assert b.lo * b.hi > 0
        return a * Interval(S * S // b.hi, -((-S * S) // b.lo))

    def __float__(a):
        return (a.lo + a.hi) / (2 * S)

    def __repr__(a):
        return f"{float(a):.12g}"


zero = Interval(0)
vec = [Interval(x - rad, x + rad) for x in data["center"]]
B = list(C(range(10), 4))
idx = {b: i for i, b in enumerate(B)}
pairs = [(2 * i, 2 * i + 1, 2 * j, 2 * j + 1) for i, j in E]


def wedge(i, j):
    if set(i) & set(j):
        return (), 0
    return tuple(sorted(i + j)), (-1) ** sum(a > b for a in i for b in j)


def dot(x, y):
    return sum((p * y[k] for k, p in x.items() if k in y), zero)


blocks = defaultdict(list)
for s in B:
    blocks[tuple(j for j in range(5) if sum(i // 2 == j for i in s) % 2)].append(s)


def arr(x):
    return np.array(x, dtype=float)


def matmul(a, b):
    return [
        [sum((p * q for p, q in zip(row, col)), zero) for col in zip(*b)] for row in a
    ]


def tr(m):
    return list(map(list, zip(*m)))


def gram(m):
    return matmul(tr(m), m)


def inertia(m):
    # No symmetric pivoting required on the chosen slice.
    z = [row[:] for row in m]
    sign = []
    for i in range(len(z)):
        p = z[i][i]
        assert p.lo * p.hi > 0, (i, p)
        sign.append(1 if p.lo > 0 else -1)
        for j in range(i + 1, len(z)):
            b = z[j][i] / p
            for k in range(i + 1, len(z)):
                z[j][k] -= b * z[i][k]
    return sign


def rotations(x, imag):
    out = []
    for i, j in C(range(10), 2):
        rot = defaultdict(lambda: zero)
        for s, t in x.items():
            for a, b, sg in [(i, j, 1), (j, i, 1 if imag else -1)]:
                if a in s and b not in s:
                    w = tuple(z for z in s if z != a)
                    blade, sign = wedge((b,), w)
                    rot[blade] += sg * sign * ((-1) ** s.index(a)) * t
        out.append(rot)
    if imag:
        out.extend({s: t for s, t in x.items() if i in s} for i in range(10))
    return out


def slice_check(M, G, R):
    # G contains constraint gradients as rows. Independent columns of R
    # are symmetry directions. Pin pivot coordinates for a transverse slice.
    n = len(M)
    r = np.linalg.matrix_rank(arr(R), tol=1e-8)
    if r:
        cols = qr(arr(R), pivoting=True)[2][:r]
        rot = [[row[j] for j in cols] for row in R]
        assert inertia(gram(rot)) == [1] * r
        fix = qr(arr(rot).T, pivoting=True)[2][:r]
    else:
        fix = []
    A = G + [[Interval(int(i == j)) for j in range(n)] for i in fix]
    if A:
        k = len(A)
        piv = list(qr(arr(A), pivoting=True)[2][:k])
        rest = [i for i in range(n) if i not in piv]
        z = [row[:] for row in A]
        for j, b in enumerate(piv):
            h = max(range(j, k), key=lambda other: abs(float(z[other][b])))
            z[j], z[h] = z[h], z[j]
            z[j] = [t / z[j][b] for t in z[j]]
            for other in range(k):
                if other != j:
                    z[other] = [t - z[other][b] * v for t, v in zip(z[other], z[j])]
        U = [
            [-z[piv.index(i)][j] if i in piv else Interval(int(i == j)) for j in rest]
            for i in range(n)
        ]
        Q = matmul(tr(U), matmul(M, U)) if rest else []
    else:
        Q = M
    signs = inertia(Q)
    return signs.count(-1), r, signs.count(1)


def field(branch, imag=False, save=True):
    start = 10 * branch
    ids = lab[branch]
    x = {s: vec[start + j] for s, j in zip(pairs, ids)}
    a, b, c = vec[start + 1 + max(ids) : start + 4 + max(ids)]
    t = [sum(v * v for s, v in x.items() if i in s) for i in range(10)]
    assert all(v.lo > 0 for v in x.values()) and min(v.lo for v in t[:4]) > max(
        v.hi for v in t[4:]
    )
    rots = rotations(x, imag)

    # DT off diagonal is real symmetric or purely imaginary skew.
    def DT(s):
        v = defaultdict(lambda: zero)
        for i, k in enumerate(s):
            w = s[:i] + s[i + 1 :]
            for other in range(10):
                blade, sg = wedge((other,), w)
                if blade in x:
                    z = x[blade] * ((-1) ** i) * sg
                    v[k, other] += z
                    v[other, k] += (-1 if imag else 1) * z
        return v

    def WX(s):
        v = defaultdict(lambda: zero)
        for q, p in x.items():
            h, sg = wedge(s, q)
            if sg:
                v[h] += sg * p
        return v

    Y = defaultdict(lambda: zero)
    for s, p in x.items():
        for h, z in WX(s).items():
            Y[h] += p * z
    group = Counter()
    tangent = []
    full = np.zeros((210, 210))
    low = np.zeros_like(full)
    G = np.zeros((3, 210))
    for mask, blades in blocks.items():
        m = len(blades)
        dt = list(map(DT, blades))
        wx = list(map(WX, blades))

        def cell(i, j):
            s, q = blades[i], blades[j]
            h, sg = wedge(s, q)
            hw = 8 * dot(wx[i], wx[j]) + (-4 if imag else 4) * sg * Y.get(h, zero)
            hs = 2 * dot(dt[i], dt[j])
            hl = 2 * sum(
                (
                    z * dt[j][k, other] / (t[k] - t[other])
                    for (k, other), z in dt[i].items()
                    if k < 4 <= other and (k, other) in dt[j]
                ),
                zero,
            )
            if i == j:
                hs += 4 * sum(t[k] for k in s)
                hl += 2 * sum(k < 4 for k in s)
            return hw - b * hs - 2 * c * hl - (8 * a if i == j else 0), hl

        entries = [[cell(i, j) for j in range(m)] for i in range(m)]
        M = [[e[0] for e in row] for row in entries]
        inds = [idx[s] for s in blades]
        full[np.ix_(inds, inds)] = arr(M)
        low[np.ix_(inds, inds)] = arr([[e[1] for e in row] for row in entries])
        g = []
        if mask == () and not imag:
            g = [
                [2 * x[s] for s in blades],
                [4 * x[s] * sum(t[i] for i in s) for s in blades],
                [2 * x[s] * sum(i < 4 for i in s) for s in blades],
            ]
            G[:, inds] = arr(g)
        R = [[rot.get(s, zero) for rot in rots] for s in blades]
        assert abs(arr(M) @ arr(R)).max() < 1e-10
        signs = slice_check(M, g, R)
        Q = null_space(arr(g)) if g else np.eye(m)
        eig = np.linalg.eigvalsh(Q.T @ arr(M) @ Q)
        assert (
            tuple(
                [
                    int(sum(eig < -1e-7)),
                    int(sum(abs(eig) <= 1e-7)),
                    int(sum(eig > 1e-7)),
                ]
            )
            == signs
        )
        tangent.extend(eig)
        group[len(mask), signs] += 1
    tag = ["minus", "plus"][branch] + ("_imag" if imag else "_real")
    print(tag, "p2", (dot(Y, Y) + Interval(58) / 27) / 36, "occupations", t[::2])
    print("blocks", group)
    print(
        "inertia - 0 +",
        sum(i < -1e-7 for i in tangent),
        sum(abs(i) < 1e-7 for i in tangent),
        sum(i > 1e-7 for i in tangent),
        "nearest negative",
        max(i for i in tangent if i < -1e-7),
        "max",
        max(tangent),
    )
    if save:
        dest = base / "matrices"
        dest.mkdir(exist_ok=True)
        np.savez_compressed(
            dest / (tag + ".npz"),
            basis=B,
            H=full,
            HL=low,
            G=G,
            eig=sorted(tangent),
            x=arr([x.get(s, zero) for s in B]),
            mult=arr([4 * a, b, 2 * c]),
        )


if __name__ == "__main__":
    cert(data)
    for branch in [0, 1]:
        for im in [False, True]:
            field(branch, im)
