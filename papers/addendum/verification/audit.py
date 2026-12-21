"""Independent exact arithmetic using only Python fractions and polynomial interpolation."""
from fractions import Fraction as F
import json
from pathlib import Path
from itertools import combinations_with_replacement
if not __debug__:raise RuntimeError('Assertions required')
src=Path(__file__).parent
S=F(56,27); D=4-S; goal=F(32,25)
def extrema(f):
    a=(f(F(1))+f(F(-1)))/2-f(F(0))
    b=(f(F(1))-f(F(-1)))/2
    assert a<0
    return -b/(2*a),f(-b/(2*a))
data=json.loads((src/'weights.json').read_text())
w={(i,j):F(l) for i,j,l in data}
# Reconstruct the support printed in the manuscript (three groups per row).
lines=(src.parent/'source/Addendum.tex').read_text().split(r'\(r\)&\(s\)&')[-1]
rows=lines.split(r'\midrule',1)[1].split(r'\bottomrule',1)[0].strip().splitlines()
support=[]
for row in rows:
    fields=row.split(r'\\')[0].split('&')
    assert len(fields)==6
    for i,cols in zip(fields[::2],fields[1::2]):
        if i:
            support.extend((int(i),int(j)) for j in cols.split(','))
assert len(support)==53 and set(support)==set(w)
print('All 53 index pairs in the manuscript agree with the weights.')
assert len(w)==len(data)==53 and min(w.values())>0
for i,j in combinations_with_replacement(range(10),2):
    t=[2*int(k==i)+2*int(k==j) for k in range(10)]
    x=[a-b for a,b in zip(t,t[1:])]
    x += [F('.7051')-t[0],t[9]-F('.115'),F('2.586')-sum(t[:4]),F('2.001')-sum(t[:3]),
          t[7]+F('1.1')*t[9]-F('.397'),t[5]+F('.65')*t[9]-F('.3358')]
    B=sum(q*q for q in t)+sum(l*x[r]*x[s] for (r,s),l in w.items())
    assert B==F(90642113,43750000)<S
print(len(w),'positive products. All 55 values agree with',B,'gap',S-B)
def low(t):
    return F(24321029,16404696)*t*t+F(9784832,10252935)*t+F(11751374,10252935)
for w,t,j,h in [('1.28','.7051','.115','.6')]:
    w,t,j,h=map(F,[w,t,j,h])
    def cap(t):
        a=1-t
        return (3*D-h*(3*(8*t-S+16*a*a/9-4*t*t)-16*a*t)+F(32,9)*h*a*a/(1-h))/4
    assert cap(t)<w and cap(t+1)<cap(t-1) and cap(t+1)+cap(t-1)<2*cap(t)
    assert low(j)<w
    print('Extreme axes at',w,'margins',w-cap(t),w-low(j))
# New projections. Eliminate x, check monotonicity on the full triangle.
for s,k,c,coeff,num in [
    ('3.2','1.1','.397',('1','4','-5'),'32396543/8820000000'),
    ('2.4','.65','.3358',('5/8','19/4','-5797/1400'),'2091297167/3500743640625')]:
    s,k,c=map(F,(s,k,c));A,B,C=map(F,coeff);J=c/(1+k)
    def g(t,q):
        h=s-1;N=1+h*t
        def value(x):
            y=s*q-h*x
            return (A*N*N+B*N*y+C*y*y+4*h*x*(1-t-x))/s
        return extrema(value)[1]
    assert g(F(0),F(1))+g(F(0),F(-1))<2*g(F(0),F(0))
    end=lambda t:g(t,c-k*t)
    for t in (F(0),J):
        assert g(t,c-k*t+1)>g(t,c-k*t-1) and end(t+1)>end(t-1)
    assert goal-end(J)==F(num)
    print('New scale',s,'gap',goal-end(J))
u,m,l=map(F,['.7051','2.001','2.586'])
p=F('.514')
assert 2*(1-u)**2+(1-m+2*u)**2+(1-l+m)**2<p
A,b=F('1.785'),F('.40824')
assert A*(A-3*b)>1 and (A-b)*(A-2*b)>F(4,3)
assert (A-b*m)**2+2*(1-u)**2+(1-m+2*u)**2<goal
assert (6-l)**2/12+(p+F('.28')**2)/2<goal
for row in [('.18','2.0051825','.3742464','.28','.49'),('.27','2.1915126','.4292664','.49','.55'),('.38','2.4176569','.493454','.55','.718')]:
    tau,d,k,lo,hi=map(F,row)
    r=d-4*k;z=tau*tau/d;y=d-3*k-z;x=d-k-1/y
    assert min(r,x,y,z)>0 and 1/r+tau*tau/y<=d
    assert F('1.154701')**2>F(4,3) and F('1.154701')+F(3,2)*tau*tau/x<=d-2*k
    assert d-k*l-tau*hi>0
    cap=max((d-k*l-tau*v)**2+(p+v*v)/2 for v in [lo,hi])
    assert goal-cap > (F('.0013') if tau==F('.27') else F('.0020'))
    print('Supporting line',tau,'margin',goal-cap)
assert p<hi*hi
for m,j,a in [('.6385','.2224','.675')]:
    m,j,a=map(F,[m,j,a]);k=F(2,3);H=3*k*m;h=4*m-2
    v=lambda t:S-t*t-(4-t)**2/9
    lo=lambda t:(10-20*t)/27-2*t*t-h*t*(F(20,27)-2*t/3)-(h/2)**2*v(t)
    high=lambda t:2*t*t-2*H*t*(F(20,27)-2*t/3)+H**2*v(t)+6*k*k*(1-t)**2-3*k*(2*t*F(31,27)-4*t*(1-t))
    assert lo(j)>0 and lo(F(1))<lo(F(-1)) and lo(j+1)<lo(j-1)
    pack=S-(3*a*a+6*j*j+(4-3*a-6*j)**2)
    assert pack>0 and high(a)<0 and high(a+1)<high(a-1) and high(a+1)+high(a-1)<2*high(a)
    print('m',m,'margins',lo(j),pack,-high(a))
assert (goal+F(58,27))/36==F(1157,12150)<F(93,972)
print('All exact arithmetic checks passed.')
