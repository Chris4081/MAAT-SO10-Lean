"""Exact check of the signed pairing family, using exterior coordinates. Python 3 + SymPy."""
from itertools import combinations
from sympy import symbols, expand, factor, Rational, eye, zeros, diag

s = symbols('s', real=True)
def sign(a, b):
    return (-1)**sum(x > y for x in a for y in b)

def family(m):
    return { (2*i,2*i+1,2*j,2*j+1): (1 if (i,j)==(0,1) else s)
             for i,j in combinations(range(m),2) }

def gram(x, n, k):
    left=list(combinations(range(n),k))
    right=list(combinations(range(n),4-k))
    A=zeros(len(left), len(right))
    for j,b in enumerate(right):
        for i,a in enumerate(left):
            key=tuple(sorted(a+b))
            if key in x: A[i,j]=sign(a,b)*x[key]
    return A*A.T

def wedge(x):
    y={}
    for u,a in x.items():
        for v,b in x.items():
            if set(u).isdisjoint(v):
                w=tuple(sorted(u+v))
                y[w]=y.get(w,0)+sign(u,v)*a*b
    return sum(a**2 for a in y.values())

x=family(5)
L=sum(a*a for a in x.values())
T=gram(x,10,1)
U=gram(x,10,2)
assert (T-diag(*([1+3*s**2]*4+[4*s**2]*6))).applyfunc(expand)==zeros(10)
assert expand(T.trace()-4*L)==expand(U.trace()-6*L)==0
p1=factor((T*T).trace()/(16*L**2))
p2=factor((U*U).trace()/(36*L**2))
W=factor(wedge(x)/L**2)
assert factor(W-(2-32*p1+36*p2))==0
assert factor(W*L**2-3*(2*s+4*s**2)**2-2*(6*s**2)**2)==0
assert factor(p1-Rational(1,10)-Rational(3,20)*((1-s**2)/L)**2)==0
gap=factor(1+20*p1-36*p2)
assert factor(gap-24*s**2*(1-s)**2/L**2)==0
print('p1 =', p1, '\np2 =', p2, '\nW =', W, '\ngap =', gap)
for t in [-1, -Rational(1,3),0,Rational(1,3),1]:
    print('s =', t, 'p1,p2,affine =', *(p.subs(s,t) for p in (p1,p2,(1+20*p1)/36)))
assert [p2.subs(s,Rational(a,3)) for a in (1,-1)]==[Rational(89,972),Rational(65,972)]
assert p1.subs(s,Rational(1,3))==Rational(7,54)
assert factor((1+20*p1.subs(s,Rational(1,3)))/36)==Rational(97,972)
y={a:1 for a in family(6)}
assert gram(y,12,1)==5*eye(12) and wedge(y)==540
print('Y6: p1, p2 =', Rational((gram(y,12,1)**2).trace(),16*225),Rational((gram(y,12,2)**2).trace(),36*225))
