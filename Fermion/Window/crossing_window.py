"""Uniform stationary branches near the crossing. Standard library, exact fractions.

Use x_01, x_02, ..., x_34, a, b, c. Bound the fixed point equation
z -> z - J(center)^(-1) F(z,L) in the sup norm on a rational box.
An independent polynomial expansion computes a bound for every Jacobian
entry from the absolute coefficients on that box.
"""
from fractions import Fraction as Q
from itertools import combinations as choose
from math import prod
from pathlib import Path
import json

edges = list(choose(range(5), 2))
n = 13
p = 10**12
L0 = Q(2562045564859, p)
delta = Q(1, 10**8)
radius = Q(1, 10**7)
masks = [(0,1,2,2,3,4,4,5,5,6), (0,1,2,2,1,2,2,3,3,4)]
data = json.loads((Path(__file__).resolve().parents[1] / "SymCheck/cert.json").read_text())
scale = data['scale']
X = [Q(t, scale) for t in data["center"]]
assert abs(X[-1] - L0) + Q(data["radius"], scale) < delta


def add(poly, term, coeff):
    key = tuple(sorted(term))
    poly[key] = poly.get(key, 0) + coeff


def equations():
    # W/4 - a N - b D/2 - c (d_0 + d_1)
    f = {}
    out = [{} for _ in range(n)]
    for V in choose(range(5), 4):
        h = [tuple(edges.index(tuple(sorted(e))) for e in ((V[0],j), tuple(k for k in V[1:] if k != j)))
             for j in V[1:]]
        for x in h:
            for y in h:
                add(f, x+y, 1)
    for i, e in enumerate(edges):
        top = sum(k < 2 for k in e)
        add(f, (i,i,10), -1)
        add(f, (i,i,12), -top)
        add(out[10], (i,i), 1)
        add(out[12], (i,i), 2*top)
        for j, g in enumerate(edges):
            common = len(set(e) & set(g))
            if common:
                add(f, (i,i,j,j,11), -Q(common,2))
                add(out[11], (i,i,j,j), 27*common)
    for term, a in f.items():
        for k, i in enumerate(term):
            if i < 10:
                add(out[i], term[:k]+term[k+1:], Q(a,2))
    out[10][()] = -1
    out[11][()] = -28
    out[12][()] = -L0
    return out


def inverse(matrix):
    rows = [list(row)+[Q(i == j) for j in range(n)] for i,row in enumerate(matrix)]
    for i in range(n):
        k = next(k for k in range(i,n) if rows[k][i])
        rows[k], rows[i] = rows[i], rows[k]
        rows[i] = [x/rows[i][i] for x in rows[i]]
        for k in range(n):
            if k != i:
                rows[k] = [x-rows[k][i]*y for x,y in zip(rows[k], rows[i])]
    assert all(row[j] == (i == j) for i,row in enumerate(rows) for j in range(n))
    return [row[n:] for row in rows]


def check(branch):
    offset = 10*branch
    mask = masks[branch]
    indices = list(mask)+list(range(max(mask)+1,max(mask)+4))
    center = [Q(round(X[offset+j]*p),p) for j in indices]
    assert all(abs(x-X[offset+j])+Q(data["radius"],scale) < radius
               for x,j in zip(center,indices))
    assert min(center[:10]) > radius
    deg = [[sum((center[i]+sgn*radius)**2 for i,e in enumerate(edges) if v in e)
            for v in range(5)] for sgn in (-1,1)]
    assert min(deg[0][:2]) > Q(1,2) > max(deg[1][2:])
    assert (deg[0][0] > Q(7,10) if not branch else max(deg[1]) < Q(65,100))
    J = []
    error = []
    val = []
    for row in equations():
        val.append(sum(a*prod(center[i] for i in term) for term,a in row.items()))
        linear = [Q(0)]*n
        err = Q(0)
        for term, a in row.items():
            for k, i in enumerate(term):
                rem = term[:k]+term[k+1:]
                v = prod(center[j] for j in rem)
                linear[i] += a*v
                err += abs(a)*(prod(abs(center[j])+radius for j in rem)-abs(v))
        J.append(linear)
        error.append(err)
    A = inverse(J)
    shift = max((abs(sum(a*v for a,v in zip(row,val)))+delta*abs(row[-1]))/radius for row in A)
    lip = max(sum(abs(a)*v for a,v in zip(row,error)) for row in A)
    print(('minus','plus')[branch], 'integer center / 10^12', *(int(x*p) for x in center))
    print('upper bounds in millionths, shift/radius and Lipschitz',
          -(-10**6*shift//1), -(-10**6*lip//1))
    print('slope bounds', float((center[-1]-radius)/18), float((center[-1]+radius)/18))
    assert shift <= Q((527554,218793)[branch], 10**6)
    assert lip <= Q((292,360)[branch], 10**6)
    assert lip+shift < 1
    assert (center[-1]-radius)/18 > Q((14752148,21572778)[branch],10**9)
    assert (center[-1]+radius)/18 < Q((14752160,21572790)[branch],10**9)
    return ((center[-1]-radius)/18,(center[-1]+radius)/18)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Enable assertions for this check.")
    lo, hi = check(0), check(1)
    assert 0 < lo[0] and lo[1] < hi[0]
    print('Verified two distinct analytic stationary branches on the closed interval.')
