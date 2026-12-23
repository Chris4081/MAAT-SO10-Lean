"""Independent controls using expansion along one row, without matrix inverses."""
import itertools, math
from functools import lru_cache
import numpy as np
import sympy as sp

if not __debug__: raise RuntimeError("Run with assertions enabled")
def pf(A):
    @lru_cache(None)
    def sub(I):
        if not I: return 1
        return sum((-1)**(j+1)*A[I[0],I[j]]*sub(I[1:j]+I[j+1:]) for j in range(1,len(I)))
    return sub(tuple(range(A.shape[0])))

def row_coeff(F,D):
    exact=isinstance(F,sp.MatrixBase)
    n,m=F.shape
    C=sp.zeros(n,m) if exact else np.zeros_like(F)
    for i,j in itertools.product(range(n),range(m)):
        H=F.copy()
        H[i,:]=sp.eye(m)[j,:] if exact else np.eye(m)[j]
        C[i,j]=pf(H@D@H.T)
    return C

J=sp.Matrix([[0,1],[-1,0]])
D=sp.diag(J,J,J)
U=sp.eye(6)[:4,:]
U[3,3:5]=sp.Matrix([[sp.Rational(3,5),sp.Rational(4,5)]])
x=[sp.Rational(i,10) for i in range(1,5)]
def weighted(F):
    C=row_coeff(F,D)
    a=[sum(c*c for c in C[i,:]) for i in range(4)]
    return a,sum(a),sp.prod(x)*sum(c/t for c,t in zip(a,x))
a,total,w1=weighted(U)
b,total2,w2=weighted(U[[2,3,0,1],:])
assert total==total2==sp.Rational(68,25)
assert (w1,w2)==(sp.Rational(337,12500),sp.Rational(513,12500))
print('Weighted regression:',a,b,total,w1,w2)
u=sp.Rational(1,28)
v=9*u
x=[5*u,5*u,v,v]
F=sp.diag(*map(sp.sqrt,x))@U[[2,3,0,1],:]
p=pf(2*F@D@F.T)
C=4*row_coeff(F,D)
grad2=sp.simplify(sum(c*c for c in C)-16*p**2)
L2=sp.Rational(16,27)
assert sum(x)==1 and sp.simplify(p**2-L2*u*(1-u)**3)==0
assert grad2==L2*(1-u)**2*(1-4*u)**2
print('Nonstandard maximizer:',x,'p^2 =',p**2,'grad^2 =',grad2)
# Re(complex volume) on R^8, rows e^{it} e_i/2, angular speed one.
t=sp.symbols('t',real=True)
q=sp.cos(4*t)/4
dq=sp.diff(q,t)
d2=sp.simplify(dq.subs(t,sp.pi/12)**2)
assert q.subs(t,sp.pi/12)==sp.Rational(1,8) and d2==sp.Rational(3,4)>L2
print('Four-form outside the class: directional square',d2,'>',L2)

rng=np.random.default_rng(23012613)
err=[0.,0.,0.,0.]
def unit(a): return a/np.linalg.norm(a)
def angle(F,H): return math.acos(np.clip(abs(np.vdot(F,H)),0,1))
def close(a,b,i):
    res=abs(a-b)/max(1.,abs(a),abs(b))
    err[i]=max(err[i],res)
    assert res<=2e-8,(a,b)
def upper(a,b,i):
    res=(a-b)/max(1.,abs(a),abs(b))
    err[i]=max(err[i],res)
    assert res<=2e-7,(a,b)
def invert(s,n):
    l,h=0.,1/n
    for _ in range(80):
        a=(l+h)/2
        if a*(1-a)**(n-1)<s*s: l=a
        else: h=a
    return (l+h)/2
for complex_case in [False,True]:
    def rand(*shape):
        A=rng.normal(size=shape)
        return A+1j*rng.normal(size=shape) if complex_case else A
    V=np.linalg.qr(rand(9,9))[0]
    D0=np.array(sp.diag(3*J,J,J,0*J,sp.zeros(1,1)),float)
    D=V@D0@V.T
    for n in (2,4,6):
        r=n//2
        A=3*2**r/(n-1)**((n-1)/2)
        def probe(F):
            p=abs(pf(2*F@D@F.T))
            C=(2**r)*row_coeff(F,D)
            return p,np.linalg.norm(C)**2-(n*p)**2
        top=math.asin(1/math.sqrt(n))
        prev=None
        for frac in [0.,.21,.78,1.]:
            t=frac*top
            F=np.diag([math.sin(t)]+[math.cos(t)/math.sqrt(n-1)]*(n-1))@V[:,:n].conj().T
            p,G=probe(F)
            close(p,A*math.sin(t)*math.cos(t)**(n-1),0)
            if frac: close(G,A*A*math.cos(t)**(2*n-4)*(1-n*math.sin(t)**2)**2,0)
            if prev is not None: close(angle(prev[0],F),t-prev[1],1)
            prev=(F,t)
        prev=None
        for i in range(24):
            F=unit(rand(n,9))
            p,G=probe(F)
            assert 0<p<=3/r**r+1e-10
            u=invert(p/A,n)
            upper(G,A*A*(1-u)**(n-2)*(1-n*u)**2,2)
            t=math.asin(math.sqrt(u))
            if prev is not None: upper(abs(t-prev[1]),angle(F,prev[0]),3)
            prev=(F,t)
print('144 random matrices, 24 points on sharp curves, 138 random and 18 sharp distance pairs')
print('Max scaled errors: value/gradient, angle, upper excess, lower excess',*[f'{e:.4e}' for e in err])
