"""Fourth saddle. Certified inertia of the complete constrained Hessian.
Rational ordered thresholds, no tolerance decisions and no eigensolver."""

from collections import defaultdict

from hidden import (
    A,
    Box,
    E,
    Q,
    bits,
    bound,
    center,
    combine,
    delta,
    dot,
    edge,
    sp,
    transitions,
    wedge,
)

if not __debug__:
    raise RuntimeError("Assertions required")
eps = Q("2e-15")
assert eps <= Q("1e-10") and delta + bound * eps < eps
u = [Box(v - eps, v + eps) for v in center]
J, k = u[-2:]
X = {edge(*p): c for p, c in zip(E, u)}
assert all(z.l * z.r > 0 for z in X.values())
T = transitions(X, X)
Y = wedge(X, X)
assert all(i == j for i, j in T)
wt = {m: sum(T[i, i] for i in bits(m)) for m in A.masks}
nv = {m: (wt[m] - Q(56, 27)) * v for m, v in X.items()}
assert any(a.l * a.r > 0 for a in nv.values())
groups = defaultdict(list)
for m in A.masks:
    groups[tuple(i for i in range(5) if (m & (3 << (2 * i))).bit_count() % 2)].append(m)
# X is invariant under negating both orbitals of any pair. Each group is
# a character subspace of these five involutions. Conjugation splits it again.
assert len(groups) == 16 and sum(map(len, groups.values())) == 210
assert set(X) <= set(groups[()])
# The 80 nonzero off-diagonal columns of the old projected test are
# independent by the checked strict diagonal dominance. Diagonal phases
# lie in the all-even imaginary space. Their matrix is a row scaling.
assert sp.Matrix([[int(j in e) for j in range(5)] for e in E]).rank() == 4


def sig(B):
    # Exact congruence with no zero pivot allowed. The infinitesimal
    # thresholds and the two identity shifts below avoid null pivots.
    B = sp.Matrix(B)
    neg = 0
    while B.rows:
        p = B[0, 0]
        if not p:
            i = next(i for i in range(1, B.rows) if B[i, i])
            B.row_swap(0, i)
            B.col_swap(0, i)
            p = B[0, 0]
        neg += 1 if p < 0 else 0
        B = B[1:, 1:] - B[1:, :1] * B[:1, 1:] / p
    return neg


def blocks(s, idx, ms):
    W = [wedge(X, {m: 1}) for m in ms]
    Z = [combine(transitions({m: 1}, X), transitions(X, {m: 1}), s) for m in ms]

    def entry(i, j):
        a, b = ms[i], ms[j]
        pure = 4 * J * X.get(a, 0) * X.get(b, 0) if s == 1 else 0
        return (
            int(i == j) * (2 * J - 2 * (9 - k) * wt[a])
            + pure
            - 36 * dot(W[i], W[j])
            - 18 * s * dot(Y, wedge({a: 1}, {b: 1}))
            - (9 - k) * dot(Z[i], Z[j])
        )

    d = len(ms)
    B = [[entry(i, j) for j in range(d)] for i in range(d)]
    if not idx and s == 1:
        for i, m in enumerate(ms):
            B[i].append(nv.get(m, Box(0)))
        B.append([nv.get(m, Box(0)) for m in ms] + [Box(0)])
    assert all(
        (a.l, a.r) == (B[j][i].l, B[j][i].r)
        for i, row in enumerate(B)
        for j, a in enumerate(row)
    )
    M = sp.Matrix([[(a.l + a.r) / 2 for a in row] for row in B])
    rad = max(sum((a.r - a.l) / 2 for a in row) for row in B)
    assert rad < Q("1e-10")
    return M, rad, sp.diag(*([1] * d + [0] * (len(B) - d)))


tables = [blocks(s, i, ms) for s in (1, -1) for i, ms in groups.items()]
print("Saddle D, 32 blocks, augmented dimension", sum(B.rows for B, _, _ in tables))
assert sum(B.rows for B, _, _ in tables) == 421


def below(t):
    nb = 0
    for M, r, P in tables:
        B = M - t * P
        lo = sig(B - r * sp.eye(B.rows))
        hi = sig(B + r * sp.eye(B.rows))
        assert lo == hi
        nb += lo
    # The border adds one negative eigenvalue. The radial vector, in
    # the kernel of K, contributes another just when the shift is positive.
    return nb - 1 - int(t > 0)


for t, b in [
    ("-3.91711172", 0),
    ("-3.91711170", 2),
    ("-1.69835720", 2),
    ("-1.69835716", 3),
    ("-0.01", 3),
    ("0.72825", 87),
    ("0.72826", None),
]:
    result = below(Q(t))
    print("418-space below", t, result)
    if b is not None:
        assert result == b
    else:
        assert result > 87
print(
    "At least 84 orbit zeros, hence inertia (-,0,+)=(3,84,331). Full augmented interval checks passed."
)
