"""Recompute the rational constants in the Lean benchmark. Standard library only.
This script checks arithmetic and the probe. It does not enter the Lean proof.
"""
from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("Enable assertions")

a, b = F("0.08355109347883612"), F("0.14786264428575807")
A, B = F(".0835"), F(".148")
assert a > A > 0 and B > b > 0 and 14*a*a < 16*b*b and 3*b < 8*a


def report(label, value):
    print(f"{label} = {value}  (approx. {float(value):.13g})")


def K(k, n):
    return 9*k / (8*(36+k*n))


def outer(k, n):
    return 3*(n-1)**2 - B**2/(4*K(k, n))


def cayley(t):
    return 14*t*t, 588*t**4, 168*t**3


# Joint bound and the lower bound on R. For R in [1/4, .83], the
# minimum over n of 3(n-1)^2 + 8 A R(n-R) is concave in R.
cap = B**2 / F(".4")
assert cap == F(".05476")
lo, hi = F(".25"), F(".83")
assert 3 - (6+A/4)**2/(4*(3+A)) > cap
for R in [lo, hi]:
    assert 8*A*R*(1-R) - (8*A*R)**2/12 > cap
assert F(".91")**2 < hi
assert 3/(8*F(".91")) < F(".413") and 6/(8*hi) < F(".91")
assert A/B > F(".56")
s = F(".1") * F(".56")**2 * 8*hi
gap = A - B*F(".413") - (B*F(".91"))**2 / (4*s)
assert gap > 0
report("Minimum of final quadratic in the contradiction", gap)

for n in [F(0), F(1), F(2), F("2.25"), F(3)]:
    report(f"K(4, {n})", K(F(4), n))
assert K(F(4), F(2)) == F(9,88)
assert K(F(4), F("2.25")) == F(".1")
assert K(F(4), F(3)) < F(".1")
for k, n in [(F(4), F(2)), (F("3.56"), F("1.137"))]:
    assert K(k,n) >= F(".1") and outer(k,n) > 0
    assert 6*(n-1)-2*B**2/9 > 0
    report(f"Outer bound at k={k}, N={n}", outer(k,n))
assert outer(F(4), F(2)) > F("2.94645")

# The rational multiple was chosen after exploring the Cayley ray.
n, p, c = cayley(-F(129,500))
base = 3*(n-1)**2 + a*p + b*c
w = base + K(F(".764532"),n)*c*c
assert w < 0
report("Reduced energy at the low-coupling probe", w)
n, p, c = cayley(F(1,2))
assert n == F(7,2) and (K(F(4),n)-F(".1"))*c*c == -F(441,100)
print("All rational checks passed.")
