"""Exact checks of the state families from the paper. Python 3, no dependencies."""
from collections import defaultdict
from itertools import combinations
from math import comb
from fractions import Fraction as Q
if not __debug__:
    raise RuntimeError("Enable assertions")

def purity_numerator(x, k):
    """Tr Gamma_k^2 for real integer four-forms, by a sparse Schmidt matrix."""
    by_column = defaultdict(list)
    for indices, amplitude in x.items():
        assert len(indices) == len(set(indices)) == 4 and tuple(sorted(indices)) == indices
        for row in combinations(indices, k):
            col = tuple(i for i in indices if i not in row)
            inv = sum(i > j for i in row for j in col)
            by_column[col].append((row, (-1)**inv * amplitude))
    gram = defaultdict(int)
    for column in by_column.values():
        for i, a in column:
            for j, b in column:
                gram[i, j] += a*b
    return sum(t*t for t in gram.values())

def exterior_square(x):
    y = defaultdict(int)
    for i, a in x.items():
        for j, b in x.items():
            if set(i).isdisjoint(j):
                inv = sum(r > s for r in i for s in j)
                y[tuple(sorted(i+j))] += (-1)**inv * a*b
    return sum(t*t for t in y.values())

def check(x, N, S, W):
    assert N == sum(v*v for v in x.values())
    assert S == purity_numerator(x, 1)
    assert W == exterior_square(x)
    P = purity_numerator(x, 2)
    assert 2*N*N - 2*S + P == W
    return Q(S,16*N*N), Q(P,36*N*N)

# Both sides are homogeneous quartics in the two real amplitudes.
# Fix the first at 1. Five distinct arguments determine each quartic.
for k in range(5):
    x = {(0,1,2,3):1, (4,5,6,7):k}
    p, q = check(x,1+k*k,4*(1+k**4),4*k*k)
    assert 3*q == 2*p
    y = {(0,2,4,6):1, (1,3,5,7):1}
    for i in range(8):
        y[tuple(sorted((i,(i+1)%8,(i+3)%8,8)))] = k
    assert len(y) == 10
    check(y,2+8*k*k,8*(1+3*k*k)**2+(8*k*k)**2,4)
print("Straight and curved witnesses passed direct quartic interpolation.")
t = Q(4,9)
assert (t*t+(4-t)**2/8)/16 == Q(1,9)
assert (32*Q(1,9)-2+(1-t)**2)/36 == Q(151,2916)
assert Q(2,3)*Q(7,54) == Q(84,972)
x = { (2*i,2*i+1,2*j,2*j+1): 3 if j==1 else 1 for i,j in combinations(range(5),2) }
p, q = check(x,18,672,372)
assert (p,q) == (Q(7,54),Q(89,972))
print("Paper I witness, direct one- and two-body purities:",p,q)
assert Q(1157,12150)*972 == Q('92.56')
assert q < Q(1157,12150) < min(Q(118373,1215000), Q(143,1458))
print("Comparison at 7/54 passed.")
