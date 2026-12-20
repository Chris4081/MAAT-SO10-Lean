"""Reproduce the rational bounds in the extension on page 11.

The geometric inputs are proved in Fermion/SymCheck, FourthCheck and
TailCheck. This file checks the final scalar step independently of Lean.
"""
from fractions import Fraction as Q
from itertools import product

if not __debug__:
    raise RuntimeError("Enable assertions.")

target = Q("1.3592")
bound = Q(118373,1215000)
assert (target+Q(58,27))/36 == bound < Q(143,1458)
assert Q(89,972) < bound
assert Q(112,81) == 36*Q(143,1458)-Q(58,27)
assert Q(89,972)-Q(65,972) == Q(1080,9720)*Q(2,9)
assert (625+5*81+38)*972 == 89*108**2

lines = [tuple(map(Q, triple)) for triple in [
    ("0.22","2.06782","0.3926825"),
    ("0.30","2.23563","0.4416449"),
    ("0.39","2.42164","0.4941892")]]
cuts = list(map(Q, ["0.33","0.551","0.5914","0.7703"]))
for lower,cap in [("2.5271","0.5933"), ("2.5248","0.5888")]:
    p=Q(cap)
    Ls=(Q(lower),Q("2.78768"))
    # Here v is nonnegative. For v <= .33 use (14) and (15).
    maxima=[max((6-L)**2/12 + (cuts[0]**2+p)/2 for L in Ls)]
    for k,(t,a,b) in enumerate(lines):
        corners=list(product(Ls,cuts[k:k+2]))
        assert all(a-b*L-t*v>0 for L,v in corners)
        maxima.append(max((a-b*L-t*v)**2+(v*v+p)/2 for L,v in corners))
    # For v >= .7703, keep the last line at .7703 and use W <= m^2+P.
    maxima.append(max((a-b*L-t*cuts[-1])**2+p for L in Ls))
    up=[-(-x*10**7//1) for x in maxima]
    print(lower,cap,'ceilings in units of 10^-7:',*up)
    assert all(x < target * 10**7 for x in up)
