"""Recompute both purities in ordered coordinates and prove the witness bounds."""
from collections import defaultdict
from itertools import combinations, permutations
from pathlib import Path
from math import comb
from runpy import run_path
import sys
import sympy as sp

if not __debug__:
    raise SystemExit("Run without -O")

print("Python", sys.version.split()[0], "SymPy", sp.__version__)
source = run_path(str(Path(__file__).with_name("witness.py")))
x, s, t, p, W, V, miss, T = (source[key] for key in
                             ("x", "s", "t", "p", "m2", "v2", "loss", "T"))
R = sp.Rational
a, b, c, d, e = (R(n, 100000) for n in (33465,16940,27145,12630,9820))
lo, hi = b/120, b/104
assert 0 < lo < hi and b-104*hi == 0
assert len(x) == 13 and all(len(set(I)) == 4 and I == ''.join(sorted(I))
                            and set(I) <= set("123456789X") for I in x)
assert sp.simplify(T[1,9] + 2*sp.sqrt(a*s)) == 0

# Check via all 24 permutations per amplitude. Normalize the ordered
# wavefunction by sqrt(24), so rho uses a denominator of 24.
def parity(I):
    return (-1)**sum(I[r] > I[k] for r in range(len(I)) for k in range(r+1,len(I)))

def checkzero(expr):
    rem = sp.rem(sp.expand(expr), t**2 - (b-104*s), t)
    assert sp.simplify(rem) == 0

state = {I: parity(I)*x[A] for A in x for I in permutations(A)}
assert len(state) == 24*13
for k, mass in enumerate((a,b,c,d,e)):
    checkzero(sum(u*sp.conjugate(u) for I,u in state.items()
                  if sum(i in "56789X" for i in I) == k)/24-mass)
print("PASS: ordered wavefunction gives all five masses in the fixed cut")
for k, target in enumerate((p, W-2+2*p), start=1):
    groups = defaultdict(list)
    for I, u in state.items():
        groups[I[k:]].append((I[:k],u))
    rho = defaultdict(int)
    for col in groups.values():
        for r, u in col:
            for j, v in col:
                rho[r,j] += u*sp.conjugate(v)/24
    checkzero(sum(val for (i,j),val in rho.items() if i == j)-1)
    checkzero(comb(4,k)**2*sum(val*rho[j,i] for (i,j),val in list(rho.items()))-target)
    print("PASS: ordered density",k,"has trace 1 and the predicted purity")

# Rebuild the wedge square using unordered pairs of disjoint monomials.
out = defaultdict(int)
for I, J in combinations(x,2):
    if set(I).isdisjoint(J):
        missing = tuple(sorted(set("123456789X") - set(I+J)))
        assert not (len(set(I)&set("1234")) == len(set(J)&set("1234")) == 2)
        out[missing] += 2*parity(I+J)*x[I]*x[J]
checkzero(sum(z*z for z in out.values())-W)
rows = {(i,j):z for (i,j),z in out.items() if i in "1234" and j not in "1234"}
checkzero(sum(z*z for z in rows.values())-V)
checkzero(sum(z*z for (i,j),z in rows.items() if i in "12")-miss)
print("PASS: C wedge C = 0, W, mixed norm and loss on rows 1,2")

# All comparisons below are rational. The square-root term is negative,
# so bounding it at the cutoff from opposite sides suffices.
root = R(16, 10000)
coef = R(114009,45625)
rad = R(421,240000)
poly = 64*s**2-R(5869444,136875)*s+R(41074072111103,19184400000000)
assert sp.simplify(p-(poly-coef*sp.sqrt(rad*s))) == 0
assert coef > 0 and lo*rad < root**2 < hi*rad
goal = R(56,27)
assert goal == 16*R(7,54)
left = poly.subs(s,lo)-coef*root-goal
right = goal-(poly.subs(s,hi)-coef*root)
assert left > 0 and right > 0
print("PASS: rational lower bounds for the two strict endpoint margins:",left,right)
assert 128*hi < R(5869444,136875)
print("PASS: polynomial part strictly decreasing, subtracted radical increasing")
assert sp.diff(W,s) > 0 and sp.diff(V,s)<0 and not miss.free_symbols
vmin = V.subs(s,hi)
scorelo, scorehi = (58+27*W.subs(s,u) for u in (lo,hi))
assert vmin > R(97,1000) and miss >= 0 and miss < R(11,100)*vmin
assert R(6432,100) < scorelo < scorehi < R(6435,100)
print("PASS: min v^2 =", vmin, "and minimum mass on rows 3,4 =",1-miss/vmin)
print("PASS: exact range for 58+27W =", scorelo, "to", scorehi)
