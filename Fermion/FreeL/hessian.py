"""Independent Hessian audit via rational projectors, without a tangent basis."""

from itertools import combinations
import sympy as s

if not __debug__:
    raise SystemExit("Run with Python assertions enabled.")
E = list(combinations(range(5), 2))
B = s.Matrix(5, 10, lambda i, j: int(i in E[j]))
u = s.Matrix([3] + [1] * 9)
# x=u/sqrt(18); remove the common sqrt from both gradient rows.
d = B * u.multiply_elementwise(u) / 18
g = B.T * d
Q = [
    s.Matrix(10, 10, lambda i, j: int(set(E[i] + E[j]) == set(range(5)) - {k}))
    for k in range(5)
]
h = [(u.T * q * u)[0] / 36 for q in Q]
assert (
    u.dot(u) == 18
    and 2 * d.dot(d) == s.Rational(56, 27)
    and 4 * sum(z * z for z in h) == s.Rational(31, 27)
)
a = s.Rational(29, 18)
H = 8 * s.diag(*g) + 16 * s.diag(*u) * B.T * B * s.diag(*u) / 18 - 8 * a * s.eye(10)
grad = (s.diag(*g) - a * s.eye(10)) * u
for z, q in zip(h, Q):
    v = q * u
    grad += z * v
    H += 8 * (v * v.T / 18 + z * q)
assert grad == s.zeros(10, 1)
J = s.Matrix.hstack(u, s.diag(*g) * u)
P = s.eye(10) - J * (J.T * J).inv() * J.T
assert P.rank() == 8 and P.T == P == P * P and P * J == s.zeros(10, 2)
r = s.symbols("r")
char = (P * H * P).charpoly(r).as_expr()
target = (
    r**2
    * (r + s.Rational(32, 9)) ** 4
    * (r + s.Rational(56, 9)) ** 3
    * (r + s.Rational(184, 45))
)
assert s.expand(char - target) == 0
print("Full multiplier gradient = 0. Rational tangent projector rank 8.")
print("Restricted characteristic polynomial:", s.factor(char / r**2))
print(
    "Two extra projector zeros are normal directions. Inertia on tangent space (-,0,+)=(8,0,0)."
)
