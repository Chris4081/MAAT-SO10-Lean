"""Exact rational arithmetic in Appendix A, including the two coefficient tests.
This file checks scalar calculations. The exterior-algebra steps are in the paper.
"""
from fractions import Fraction as Q
from itertools import product

if not __debug__:
    raise RuntimeError("Enable assertions (no -O flag).")

s, w = Q(56,27), Q(112,81)
j, u = Q(46,243), Q('0.689')
a, b = Q('2.5'), Q('2.76')
p, q, z = Q('0.28'), Q('0.56'), Q('0.75')
assert (w+Q(58,27))/36 == Q(143,1458)
assert (Q(31,27)+Q(58,27))/36 == Q(89,972)
assert (10*w-Q(104,9))/12 == j
assert 1+4*u-5*u*u < w and 4-10*u < 0
slope, coeff=u-j, 4-4*u-6*j
assert slope>0 and coeff>0 and 4*u<b
assert (slope+coeff/4)*a+4*j==s
r0, r1=Q('0.625'), Q('4.64')
assert (s-slope*a-4*j)/coeff>=r0 and slope/coeff<=r1
P0, P1=Q('0.5625'), Q('0.51')
assert 4+(u-2)*a+(a-4*u)*r0 == P0
assert (u-2)+r0+(4*u-a)*r1 <= P1 and -r1<=0
def P(L): return P0+P1*(L-a)
print('A1. Occupation and secant bounds passed.')
assert 2*6 >= 12 and 3*5 >= 12 and 4**2==Q(4,3)*12
assert 4*36==6*6*4
print('A2. Coefficients in (15) and equality ratio passed.')
assert Q('1.155')**2>=Q(4,3)
rows=[tuple(map(Q,row.split())) for row in [
    '0.18 2.007 0.3745 0.508 0.866 0.0162 0.476',
    '0.36 2.378 0.4821 0.4487 0.8762 0.0546 0.7535']]
for t,D,l,alpha,beta,delta,xi in rows:
    costs=[alpha,beta+delta,Q('1.155')+Q(3,2)*t*t/xi,1/beta+xi,1/alpha+t*t/beta,t*t/delta]
    margins=[D-k*l-cost for k,cost in zip([4,3,2,1,0,0],costs)]
    assert min(margins)>=0
    print('A3. Coefficient margins for t =', t, ', '.join(map(str,margins)))
def line(row,L,v):
    t,D,l,*_=row
    return (D-l*L-t*v)**2
bounds=[max((6-L)**2/12+(p*p+P(L))/2 for L in (a,b))]
for row,limits in zip(rows,[(p,q),(q,z)]):
    bounds.append(max(line(row,L,v)+(v*v+P(L))/2 for L,v in product((a,b),limits)))
bounds.append(max(line(rows[1],L,z)+P(L) for L in (a,b)))
for val, upper in zip(bounds, map(Q,['1.341284','1.378854','1.381183','1.377458'])):
    assert val<upper<w
    print('Corner maximum', val, float(val), 'margin', w-val)
print('Both weighted lines, all endpoints and all corners passed.')
