"""Independent exact evaluation. No SymPy, optimizers or Lean imports."""
from fractions import Fraction as F
from pathlib import Path
from itertools import combinations
import json
if not __debug__:raise RuntimeError('Assertions required')
S=F(56,27);w=F(251,200)
def values(*x):return tuple(map(F,x))
def abc(fn):
    c=fn(F(0));p=fn(F(1));m=fn(F(-1))
    return (p+m)/2-c,(p-m)/2,c
def vertex(fn,minimum=False):
    a,b,c=abc(fn)
    assert a>0 if minimum else a<0
    return c-b*b/(4*a)
def check():
    for s,al,k,c in [values('3.33','.306','1.14','.3954'),values('5.57','.63','2.1','.53078')]:
        h=s-1
        def Q(j,q):
            N=1+h*j
            def fun(x):
                b=s*q-h*x
                return (N*N+4*N*b-5*b*b+4*(h+al)*x*(1-j-x)+6*al*j*(1-j))/(s+al)
            return vertex(fun)
        assert abc(lambda q:Q(F(0),q))[0]<0
        for j in [F('.09'),c/(1+k)]:
            v=c-k*j
            assert Q(j,v+1)>Q(j,v-1)
        m=vertex(lambda j:Q(j,c-k*j))
        assert m<w
        print('single',s,'gap',w-m)
    s,al,d=values('2.44','1.04','2.07')
    h=s-1;H=d-1
    def Q(j,r,u):
        N=1+h*j
        def fun(x):
            b=s*r-h*x;v=s*u-h*x
            def inner(y):
                n=N+H*b;t=d*v-H*y
                return (n*n+4*n*t-5*t*t+4*H*y*(N-b-y))/d
            return (vertex(inner)+4*(h+al)*x*(1-j-x)+6*al*j*(1-j))/(s+al)
        return vertex(fun)
    c,k,l=values('.76875','1.2','1.6')
    edge=lambda j:(c-l*j)/(1+k)
    end=lambda j:c-(k+l)*j
    assert abc(lambda u:Q(F(0),edge(F(0)),u))[0]<0
    assert abc(lambda u:Q(F(0),(c-u)/k,u))[0]>0
    for j in [F('.09'),c/(1+k+l)]:
        v=edge(j)
        assert Q(j,v,v+1)>Q(j,v,v-1)
    for fn in [lambda j:Q(j,edge(j),edge(j)),lambda j:Q(j,j,end(j))]:
        gap=w-vertex(fn);assert gap>0
        print('nested gap',gap)
    W=json.loads(Path(__file__).with_name('weights.json').read_text())
    assert len(W)==54 and min(F(x[2]) for x in W)>0
    def evaluate(t):
        sl=[t[i]-t[i+1] for i in range(9)]+[F('.71545')-t[0],t[9]-F('.09'),F('2.5921')-sum(t[:4]),F('2.0113')-sum(t[:3]),t[7]+F('1.14')*t[9]-F('.3954'),t[7]+F('2.1')*t[9]-F('.53078'),t[5]+k*t[7]+l*t[9]-c]
        return sum(u*u for u in t)+sum(F(b)*sl[i]*sl[j] for i,j,b in W)
    points=[[4*F(i==j) for i in range(10)] for j in range(10)]
    sample=points+[[ (x+y)/2 for x,y in zip(A,B)] for A,B in combinations(points,2)]
    C=evaluate(points[0])
    assert all(evaluate(t)==C for t in sample) and C<S
    print('54 weights, 55 unisolvent points, spectral gap',S-C)
    L=F('2.5921');P=(4-L)**2/4
    assert (F('1.785')-F('.40824')*F('2.0113'))**2+(3-F('2.0113'))**2/3<w
    assert (6-L)**2/12+(F('.277')**2+P)/2<w and P<F('.704')**2
    for T,E,D,a,b,u,v in [values('.205','.364015','1.9846','.475','1.8229','.277','.508'),values('.34','.445489','2.2645','.4535','1.8393','.508','.704')]:
        A=D-4*E; B=D-3*E-T*T/D; beta=T*T/(D-1/A)
        assert 0<beta<B and A>0
        def poly(z):
            C=D-2*E-((z/a+a)+(4-3*z)/b+b)/4
            y=B-beta*z
            assert y>0 and C>0 and (D-E)*y>1-z if 0<=z<=F(1,3) else True
            return C*((D-E)*y-(1-z))-F(3,2)*T*T*y
        lows=[poly(F(0)),poly(F(1,3))]
        if abc(poly)[0]>0:lows.append(vertex(poly,True))
        assert min(lows)>0
        cap=max((D-L*E-T*r)**2+(r*r+P)/2 for r in (u,v))
        assert cap<w and D-L*E-T*v>=0
        print('support',T,'polynomial lower bound',min(lows),'final gap',w-cap)

    assert 58+27*w==F('91.885')
    print('Exact audit passed')
check()
def high(t):
    h=F('-.61')
    def fun(g):
        P=4*t*t-6*g*g
        c=(P+S-16*(1-t)**2/9)/2
        return F(3,4)*(4-S+h*(8*t-2*c)+h*h*(4*t*t-P))-h*4*(1-t)*(t+g)
    return vertex(fun)
def low(t):
    h,H=F('1.55'),-F(508,4235)
    assert -h/2-F(3,4)*h*h-h/(4*H)>0
    P=4*t*t
    c=t*t+(P-t*t+H*H*(S-t*t)-(3*t-H*(4-t))**2/9)/(2*H)
    R=(4-S-8*t+2*c+4*t*t-P)/2
    return (F(3,4)*(4-S+h*(8*t-2*c)+h*h*(4*t*t-P))+h*R)/(1+h)
a,b,c=abc(high)
t=F('.71545')
assert a<0 and 2*a*t+b<0 and high(t)<w
assert abc(low)[0]>0 and max(low(F(0)),low(F('.09')))<w
print('Axis margins', w-high(t), w-max(low(F(0)),low(F('.09'))))
