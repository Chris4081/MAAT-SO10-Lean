"""Independent exact evaluation. No SymPy, optimizers or Lean imports."""
from fractions import Fraction as F
from pathlib import Path
from itertools import combinations
import json
if not __debug__:raise RuntimeError('Assertions required')
S=F(56,27);w=F(1243,1000)
def values(*x):return tuple(map(F,x))
def abc(fn):
    c=fn(F(0));p=fn(F(1));m=fn(F(-1))
    return (p+m)/2-c,(p-m)/2,c
def vertex(fn,minimum=False):
    a,b,c=abc(fn)
    assert a>0 if minimum else a<0
    return c-b*b/(4*a)
def check():
    for s,al,k,c in [values('3.38','.313','1.14','.39016'),values('5.57','.63','2.1','.52263')]:
        h=s-1
        def Q(j,q):
            N=1+h*j
            def fun(x):
                b=s*q-h*x
                return (N*N+4*N*b-5*b*b+4*(h+al)*x*(1-j-x)+6*al*j*(1-j))/(s+al)
            return vertex(fun)
        assert abc(lambda q:Q(F(0),q))[0]<0
        for j in [F('.08'),c/(1+k)]:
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
    c,k,l=values('.75769','1.2','1.6')
    edge=lambda j:(c-l*j)/(1+k)
    end=lambda j:c-(k+l)*j
    assert abc(lambda u:Q(F(0),edge(F(0)),u))[0]<0
    assert abc(lambda u:Q(F(0),(c-u)/k,u))[0]>0
    for j in [F('.08'),c/(1+k+l)]:
        v=edge(j)
        assert Q(j,v,v+1)>Q(j,v,v-1)
    for fn in [lambda j:Q(j,edge(j),edge(j)),lambda j:Q(j,j,end(j))]:
        gap=w-vertex(fn);assert gap>0
        print('nested gap',gap)
    W=json.loads(Path(__file__).with_name('weights.json').read_text())
    assert len(W)==54 and min(F(x[2]) for x in W)>0
    def evaluate(t):
        sl=[t[i]-t[i+1] for i in range(9)]+[F('.7204')-t[0],t[9]-F('.08'),F('2.5601')-sum(t[:4]),F('2.0196')-sum(t[:3]),t[7]+F('1.14')*t[9]-F('.39016'),t[7]+F('2.1')*t[9]-F('.52263'),t[5]+k*t[7]+l*t[9]-c]
        return sum(u*u for u in t)+sum(F(b)*sl[i]*sl[j] for i,j,b in W)
    points=[[4*F(i==j) for i in range(10)] for j in range(10)]
    sample=points+[[ (x+y)/2 for x,y in zip(A,B)] for A,B in combinations(points,2)]
    C=evaluate(points[0])
    assert all(evaluate(t)==C for t in sample) and C<S
    print('54 weights, 55 unisolvent points, spectral gap',S-C)
    L=F('2.5601');P=(4-L)**2/4
    assert (F('1.785')-F('.40824')*F('2.0196'))**2+(3-F('2.0196'))**2/3<w

    assert F(31,27)+F('.303')**2<w and P<F('.73')**2
    for T,D,E,p,u,v in [values('.22','1.922','.34644','1.136','.303','.49'),values('.4','2.26','.44424','1.036','.49','.73')]:
        A=D-4*E; B=D-3*E-T*T/D; C=D-E-1/B; sigma=T*T/C
        assert min(A,B,C)>0 and 1/A+T*T/B<=D
        assert 1+F(3,2)*sigma<=D-2*E
        assert vertex(lambda x:p/2+2/(3*p)+sigma/2+sigma*x-(1/(3*p)-sigma/2)*x*x)<=D-2*E
        cap=max((D-L*E-T*r)**2+(r*r+P)/2 for r in (u,v))
        assert cap<w and D-L*E-T*v>=0
        print('support',T,'final gap',w-cap)
    assert 58+27*w==F('91.561')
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
t=F('.7204')
assert a<0 and 2*a*t+b<0 and high(t)<w
assert abc(low)[0]>0 and max(low(F(0)),low(F('.08')))<w
print('Axis margins', w-high(t), w-max(low(F(0)),low(F('.08'))))
