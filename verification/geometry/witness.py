"""Exact sparse coordinate check for a fixed (not necessarily natural) cut."""
from itertools import combinations
from collections import defaultdict
import sympy as sp
if not __debug__: raise SystemExit('Run without -O')
s=sp.Symbol("s",positive=True)
t=sp.Symbol("t",real=True)
L='123456789X'
a,b,c,d,e=map(sp.Rational,['.33465','.1694','.27145','.1263','.0982'])
assert a+b+c+d+e==1
c0,d0=c/146,d/72
A,B,C,D,E=map(sp.sqrt,[a,s,c0,d0,e])
q=b-104*s
x={'1234':A,'1249':10*B,'1239':t,'134X':-2*B,'348X':6*C,'2368':6*C,'137X':7*C,
   '1356':5*C,'2589':-6*D,'378X':2*D,'3579':-4*D,'4689':4*D,'567X':E}
def reduced(v):
    p=sp.Poly(sp.expand(v),t)
    return sp.simplify(sum(co*q**(k//2)*t**(k%2) for (k,),co in p.terms()))
def deg(I):return sum(i in '1234' for i in I)
for g,m in enumerate([e,d,c,b,a]):
    assert reduced(sum(z*z for i,z in x.items() if deg(i)==g)-m)==0
def sign(i,j):return (-1)**sum(u>v for u in i for v in j)
def contraction(k):
    rows=[''.join(i) for i in combinations(L,k)]
    cols=[''.join(i) for i in combinations(L,4-k)]
    G=sp.zeros(len(rows),len(cols))
    for ix,I in enumerate(rows):
        for jx,J in enumerate(cols):
            if set(I).isdisjoint(J):
                G[ix,jx]=sign(I,J)*x.get(''.join(sorted(I+J)),0)
    return G*G.T
def pur(T):return reduced(sum(a*a for a in T if a!=0))
def wedge(Y):
    w=defaultdict(int)
    for i,xi in Y.items():
        for j,xj in Y.items():
            if set(i).isdisjoint(j):
                w[''.join(sorted(set(L)-set(i+j)))]+=sign(i,j)*xi*xj
    return dict(w)
assert not wedge({i:u for i,u in x.items() if deg(i)==2})
w=wedge(x)
V={i:v for i,v in w.items() if deg(i)==1}
m2=reduced(sum(z*z for z in w.values()))
v2=reduced(sum(z*z for z in V.values()))
loss=reduced(sum(z*z for i,z in V.items() if i[0] not in '34'))
T=contraction(1)
p=pur(T)
assert T[1,9]!=0
assert sp.simplify(p-(64*s**2-5869444*s/136875+sp.Rational(41074072111103,19184400000000)
                    -sp.Rational(114009,45625)*sp.sqrt(s*d0)))==0
assert sp.simplify(m2-(4211*s/1875+sp.Rational(405117269,1752000000)))==0
assert sp.simplify(v2-4*(b-4*s)*e-10192*c0*d0)==0
assert loss==3136*c0*d0
assert sp.simplify(m2-(2-2*p+pur(contraction(2))))==0
print("PASS: all five masses, C wedge C = 0, direct one- and two-body traces")
print("tr(T^2) =",p)
print("W =",m2)
print("v² =",v2,"missed by rows 3 and 4 =",loss)
print("T[2,10] =",T[1,9],"(not a natural split)")
print("p1 target bracket", p.subs(s,b/120).evalf(), ">",sp.Rational(56,27),">",p.subs(s,b/104).evalf())
