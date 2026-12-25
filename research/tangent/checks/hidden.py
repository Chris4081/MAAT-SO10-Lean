"""A fourth saddle. Rational contraction + interval verification in physical coordinates.
No optimization or floating-point decisions. Requires only SymPy for the polynomial Jacobian.
"""

from fractions import Fraction as Q
from itertools import combinations as choose

import sympy as sp

import blades as A
from blades import bits, combine, dot, edge, flow, transitions, wedge

if not __debug__:
    raise RuntimeError("Enable assertions")


class Box:
    def __init__(self, lower, r=None):
        self.l = Q(lower)
        self.r = Q(lower if r is None else r)
        assert self.l <= self.r

    def norm(self):
        return max(abs(self.l), abs(self.r))

    def __bool__(self):
        return self.norm() != 0

    def __neg__(self):
        return Box(-self.r, -self.l)

    def __add__(self, t):
        b = as_box(t)
        return Box(self.l + b.l, self.r + b.r)

    __radd__ = __add__

    def __sub__(self, t):
        return self + (-t)

    def __rsub__(self, t):
        return (-self) + t

    def __mul__(self, t):
        b = as_box(t)
        p = [u * v for u in (self.l, self.r) for v in (b.l, b.r)]
        return Box(min(p), max(p))

    __rmul__ = __mul__

    def __pow__(self, k):
        assert type(k) is int and k >= 0
        if k == 0:
            return Box(1)
        if k == 1:
            return self
        if k % 2:
            return self * (self ** (k - 1))
        z = self ** (k // 2)
        return Box(0 if z.l <= 0 <= z.r else min(z.l**2, z.r**2), z.norm() ** 2)

    def __repr__(self):
        return "(%+.12g,%+.12g)" % (float(self.l), float(self.r))


def as_box(x):
    return x if isinstance(x, Box) else Box(x)


def between(x, lo, hi):
    assert Q(lo) < x.l and x.r < Q(hi), (x, lo, hi)


def at(p, u):
    return sum(
        (
            Q(c) * product([x ** int(k) for x, k in zip(u, m)])
            for m, c in sp.Poly(p, *var).terms()
        ),
        0,
    )


def product(seq):
    z = 1
    for v in seq:
        z *= v
    return z


# 2 by 3 bipartite coefficient support, two normal equations.
left = (0, 2, 4)
right = (1, 3)
E = [(i, j) for i, j in choose(range(5), 2) if (i in left) != (j in left)]
assert E == [(0, 1), (0, 3), (1, 2), (1, 4), (2, 3), (3, 4)]
A.zero = 0
var = sp.symbols("a b c d e f J k")
x = {edge(*p): c for p, c in zip(E, var)}
J, k = var[-2:]
Y = wedge(x, x)
T = transitions(x, x)
S = dot(T, T)


def station(m):
    w = sum(T[i, i] for i in bits(m))
    return sp.expand(9 * dot(Y, wedge(x, {m: 1})) + ((9 - k) * w - J) * x.get(m, 0))


for m in A.masks:
    if m not in x:
        assert station(m) == 0
pol = [station(m) for m in x] + [dot(x, x) - 1, S - sp.Rational(56, 27)]
center = list(
    map(
        Q,
        (
            "-0.7507978258865157",
            "-0.1993621730991229",
            "0.1987050991168392",
            "0.0619189596311632",
            "0.5896502209192266",
            "0.0745137005814726",
            "18.7864022284573728",
            "4.1067988857713127",
        ),
    )
)
radius = Q("1e-10")
box = [Box(c - radius, c + radius) for c in center]
jac = sp.Matrix(pol).jacobian(var)
D = jac.subs(dict(zip(var, center)))
M = D.inv()
assert M * D == sp.eye(8)
# The map z -> z - M F(z) is a contraction in the whole closed cube.
base = [at(p, center) for p in pol]
jj = [[at(p, box) for p in row] for row in jac.tolist()]
R = [[Q(t) for t in row] for row in M.tolist()]
delta = max(abs(sum(r * s for r, s in zip(row, base))) for row in R)
bound = max(
    sum((int(i == j) - sum(r * b[j] for r, b in zip(row, jj))).norm() for j in range(8))
    for i, row in enumerate(R)
)
print(
    "Newton map, center displacement %.5g, derivative sup-norm bound %.5g."
    % (float(delta), float(bound))
)
assert delta + bound * radius < radius and bound < 1
assert delta < Q("1e-11") and bound < Q("0.01")
print(
    "Unique zero inside the cube of radius 1/10^10. All 204 omitted real equations vanish identically."
)
A.zero = Box(0)
X = {edge(*p): c for p, c in zip(E, box)}
J, k = box[-2:]
Y = wedge(X, X)
T, U = transitions(X, X), transitions(X, X, 2)
assert all(i == j for i, j in T)
tau = [T[1 << (2 * i), 1 << (2 * i)] for i in range(5)]
assert all(
    (tau[i] - tau[j]).norm() > 0 and (tau[i] - tau[j]).l * (tau[i] - tau[j]).r > 0
    for i, j in choose(range(5), 2)
)
q = 27 * dot(U, U)
between(q, "83.91262", "83.91263")
between(58 + 27 * dot(Y, Y), "83.91262", "83.91263")
between(k, "4.10679", "4.10681")
print("q", q, "k", k, "occupations per pair", tau)
wt = {m: sum(T[i, i] for i in bits(m)) for m in A.masks}
assert (wt[edge(0, 1)] - wt[edge(3, 4)]).l > 0
D = {m: sum(x * x for n, x in X.items() if (n & m).bit_count() == 1) for m in A.masks}
assert all(not D[m] for m in X)


def K(u, v, imag=False):
    a = -1 if imag else 1

    def Z(s):
        return combine(transitions(s, X), transitions(X, s), a)

    return (
        2 * J * dot(u, v)
        - 9 * (4 * dot(wedge(u, X), wedge(v, X)) + 2 * a * dot(Y, wedge(u, v)))
        - (9 - k)
        * (dot(Z(u), Z(v)) + 2 * sum(wt[i] * u[i] * v[i] for i in u.keys() & v.keys()))
    )


# Five pair sums s_i, z_A.v=s_i+s_j−t.s. Independent shifts on both
# sides leave the variation unchanged. Fix s_0=s_1=0, eliminate s_3.
def tilt(i):
    return {m: (int(bool(m & (1 << (2 * i)))) - tau[i]) * v for m, v in X.items()}


Z = [tilt(i) for i in range(5)]
h = [sum(wt[m] * X[m] * w[m] for m in X) for w in Z]
assert h[3].r < Q("-.01")
u, v = [combine(A.scale(Z[i], h[3]), Z[3], -h[i]) for i in (2, 4)]
a, b, c = K(u, u), K(u, v), K(v, v)
print("Two effective tilts: diagonal", a, c, "mixed", b, "determinant", a * c - b * b)
assert a.l > 0 and (a * c - b * b).l > Q("0.00000525")
# Full 90 by 90 matrix. Diagonal dominance after dropping structural zeros.
# Real-imaginary cross terms vanish by conjugation. All paired/odd terms checked.
for im in (False, True):
    cols = []
    for i, j in choose(range(10), 2):
        col = {m: 4 * D[m] * v for m, v in flow(X, i, j, im).items() if D[m]}
        assert not X.keys() & col.keys()
        if col:
            cols.append(col)
    assert len(cols) == 40
    M = [[K(s, t, im) for t in cols] for s in cols]
    margin = min(
        row[i].l - sum(v.norm() for j, v in enumerate(row) if i != j)
        for i, row in enumerate(M)
    )
    assert margin > Q("0.0009")
    assert all(
        not K(z, {edge(i, j): 1}, im) for z in cols for i, j in choose(range(5), 2)
    )
    print("P block", int(im), "40 nonzero, 5 zero, diagonal dominance > 9/10000.")
# A paired variation outside the support, hence automatically tangent.
w = {edge(0, 2): 1, edge(0, 4): 1, edge(1, 3): -1, edge(2, 4): -1}
assert not w.keys() & X.keys()
test = K(w, w)
print("Hidden paired tangent K(w,w)", test)
assert test.r < -10
print("Strict saddle. The restricted tests and tilts miss it in this frame.")

# Inputs to the conditional Lean theorem PairProbe.hidden_direction.
a, b, c, d, e, f = box[:6]
assert (
    (c + e).l >= Q(".788355")
    and (d + f).l >= Q(".136432")
    and (-(a + b)).l >= Q(".950159")
)
assert k.r <= Q("4.1068") and J.r <= Q("18.786403")
Jdirect = 9 * dot(Y, Y) + (9 - k) * dot(T, T)
assert Jdirect.r <= Q("18.786403")
assert test.r < -Q("15.43")


# Independent quartic polarization, no K routine.
def phi(y):
    rho = transitions(y, y)
    z = wedge(y, y)
    return 9 * dot(z, z) + (9 - k) * dot(rho, rho) - J * dot(y, y) ** 2


second = phi(X) + phi(w) - Q(1, 2) * (phi(combine(X, w)) + phi(combine(X, w, -1)))
assert second.r < -Q("15.43")
print("All scalar inputs of hidden_direction verified. Direct quartic check agrees.")
# Refinement. Only the four vacant paired coordinates in this particular frame.
empty = [{edge(*pair): 1} for pair in [(0, 2), (0, 4), (1, 3), (2, 4)]]
for im in [False, True]:
    H = [[K(r, s, im) for s in empty] for r in empty]
    if not im:
        assert all(not K(r, s) for r in empty for s in Z)
    assert all(H[i][i].l > 8 for i in range(4))
    assert all(
        (H[i][i] * H[j][j] - H[i][j] ** 2).l > Q("1.9") for i, j in choose(range(4), 2)
    )

    def det3(i, j, k):
        a, b, c = H[i][i], H[j][j], H[k][k]
        x, y, z = H[i][j], H[i][k], H[j][k]
        return a * b * c + 2 * x * y * z - a * z**2 - b * y**2 - c * x**2

    assert all(det3(*ix).r < -124 for ix in choose(range(4), 3))
    print(
        "Vacant block",
        int(im),
        "all 6 principal minors of order 2 > 1.9, all 4 of order 3 < -124.",
    )
w3 = {edge(0, 2): 2, edge(1, 3): -2, edge(2, 4): -1}
assert K(w3, w3).r < -Q("3.66")
print("Three-coordinate witness K", K(w3, w3))
