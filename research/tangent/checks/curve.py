"""An exact admissible curve tangent to the minimal K eigenspace."""

import sympy as sp

from blades import choose, dot, edge, flow, masks, transitions, wedge

if not __debug__:
    raise RuntimeError("Enable assertions")
a, t, u = sp.symbols("a t u", real=True)
x = {edge(i, j): 3 if j == 1 else 1 for i, j in choose(range(5), 2)}
z = {**x, edge(0, 1): a, masks[35]: t, masks[111]: t}
# Real generators, imaginary ones pair to zero in the real scalar product.
assert all(not sp.expand(dot(z, flow(x, i, j, False))) for i, j in choose(range(10), 2))


def even(f):
    p = sp.Poly(sp.expand(f), t)
    assert all(not k % 2 for (k,), _ in p.terms())
    return sum(c * u ** (k // 2) for (k,), c in p.terms())


T = transitions(z, z)
U = transitions(z, z, 2)
Y = wedge(z, z)
assert all(i == j for i, j in T)
N = even(dot(z, z))
S = even(dot(T, T))
W = even(dot(Y, Y))
R = even(dot(U, U))


def eq(x, y):
    assert not sp.expand(x - y)


eq(N, a * a + 9 + 2 * u)
eq(S, 4 * (a * a + 3 + u) ** 2 + 4 * (4 + u) ** 2 + 32)
eq(W, 12 * a * a + 8 * a * u + 48 * a + 4 * u**2 + 16 * u + 120)
eq(W, 2 * N * N - 2 * S + R)
eq(dot(x, z), 3 * a + 9)
F = 27 * S - 56 * N**2
J = 27 * W - 31 * N**2 + 48 * ((a - 3) ** 2 / 2 + 2 * u) * N
eq(
    F + J,
    45 * (a - 3) ** 4
    + 396 * (a - 3) ** 3
    + 12 * (a - 3) ** 2 * u
    + 972 * (a - 3) ** 2
    + 168 * u * u,
)
print(
    "Exact marginal expressions, overlap and 45 real generators agree. The 55 imaginary directions are orthogonal by reality."
)
root = sp.sqrt((u + 45 + 3 * sp.sqrt(3 * u**2 + 192 * u + 576)) / 13)
assert not sp.simplify(F.subs(a, root))


def series(e):
    return sp.series(e.subs(a, root), u, 0, 3).removeO()


q = series(58 + 27 * W / N**2)
d2 = series(2 - 2 * (3 * a + 9) / sp.sqrt(18 * N))
eq(q, 89 - 16 * u / 3 + 157 * u * u / 108)
eq(d2, u / 9 - 19 * u * u / 1296)
eq(sp.series((89 - q) / d2, u, 0, 2).removeO(), 48 - 27 * u / 4)
print("q =", q, "+ O(u^3)")
print("d^2 to reference =", d2, "+ O(u^3)")
print("(89-q)/d^2 = 48 - 27*u/4 + O(u^2). Orbit step is analytic.")
