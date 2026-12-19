"""Explore the effect of the hyperplane constant in the same two ranges.

Optional tool. Requires NumPy, SciPy and SymPy. Lean imports no optimizer.
For each floating-point solution we reconstruct a positive rational identity.
Different LP bases may give different multipliers. The checked-in Lean proof
and check_ninth.py work regardless of which basis SciPy returns.
"""
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from math import lcm
import numpy as np
from scipy.optimize import linprog
import sympy as sp

a = Q('0.08355109347883612')
b = Q('0.14786264428575807')


def proof(lo, hi, factor, bound, cut):
    # t_1,...,t_10, R are the 11 independent variables. N follows from the trace.
    # The last coefficient is the independent variable W of weight two.
    vectors = np.eye(11, dtype=object)
    t = vectors[:10]
    R = vectors[-1]
    n = sum(t)*Q(1,4)
    indices = list(combinations_with_replacement(range(11),2))

    def prod(x,y):
        return np.array([x[i]*y[j]+(0 if i==j else x[j]*y[i]) for i,j in indices]+[0],
                        dtype=object)

    W = np.eye(67, dtype=object)[-1]
    n2 = prod(n,n)
    D = 4*n2-sum(prod(x,x) for x in t)
    P = 2*D-W
    gaps = list(t[:-1]-t[1:])+[t[-1],n-t[0],2*n+R-sum(t[:3]),3*n+R-sum(t[:5]),
                              R-lo*n,hi*n-R]
    columns = [n2]+[prod(x,y) for x,y in combinations_with_replacement(gaps,2)]
    columns.append(6*prod(t[0],n-t[0])+factor*prod(n-t[0],n-t[0])-W)
    for k in (6,7):
        columns.append(6*sum(prod(x,n-x) for x in t[k:])-(8-k)*W)
    columns.append(7*(P-8*prod(R,n-R))-W)
    if cut=='deletion':
        columns.append(D+prod(t[9],4*n+6*t[0]-8*t[9])-2*W)
    elif cut:
        columns.append(4*D+44*prod(t[9],n-t[9])-8*W)
    columns.extend([W,3*D-4*W])
    target = P-bound*n2
    lp = linprog([-1]+[0]*(len(columns)-1), A_eq=np.array(columns,dtype=float).T,
                 b_eq=np.asarray(target,dtype=float), method="highs")
    assert lp.success
    keep = np.flatnonzero(lp.x>1e-8)
    A = sp.Matrix([columns[j].tolist() for j in keep]).T
    rhs = sp.Matrix(target.tolist())
    x = A.gauss_jordan_solve(rhs)[0]
    assert A*x == rhs and min(x)>0 and keep[0]==0
    return bound+Q(str(x[0])), len(keep), lcm(*(w.q for w in x))


def run():
    # The first three rows isolate effects within this fixed certificate family.
    for factor,cut,goal in [(2,False,'1.79'),(1,False,'1.798'),(2,True,'1.796'),(1,True,'1.804'),
                            (1,'deletion','1.81')]:
        p=Q(goal)
        rows=[proof(lo,hi,factor,p,cut) for lo,hi in
              [(Q(0),Q('0.29')),(Q('0.29'),Q('0.36'))]]
        print('factor',factor,'additional cut',cut,'P/N^2 >=',goal)
        for val,count,den in rows:
            print('  reconstructed coefficient', val, 'terms',count,'common denominator',den)
        # Necessary cutoffs for the square-completion step based only on p.
        K=b*b/(4*(3-9/(3+a*p)))
        kappa=8*b*b/(3-(3+b*b/9)**2/(3+a*p))
        print('  square-completion cutoffs only',round(float(K),10),round(float(kappa),10))


if __name__ == '__main__':
    run()
