"""Numerical controls. Python 3 + NumPy. Uses Christof Krieg's exterior.py."""
from exterior import *
rng=np.random.default_rng(41391)
def maskin(n,k):return np.array([(m&15).bit_count()==k for m in basis(10,n)])
def rnd(n,k,cx):return unit(vec(10,n,rng,cx)*maskin(n,k))
def prod(x,z):return wedge(x,z,10,{45:2,210:4}[len(x)],{45:2,210:4}[len(z)])
def sq(x):return prod(x,x)
def length(x):return np.sqrt(norm(x))
def pair(J,Y):return abs(wedge(J,Y,10,2,8)[0])
def check(J,F,C,E,B,H):
    lam=np.linalg.svd(J[maskin(2,1)].reshape(4,6),compute_uv=False)
    L=norm(lam[:2])
    K=1+np.sqrt(max(0,L*(1-L)))
    f=length(sq(F))
    jf=norm(prod(J,F))
    r=np.sqrt(max(0,1-f*f))
    old=1.25+r/4 if f<=.8 else (5-f)/3
    assert jf<=min(K,old)+2e-10
    for ell in (.1,.3,.5,1.):
        D=8/7+np.hypot(4/21,ell)
        M=max(min(D,K+ell),(L+K+np.hypot(L-K,2*ell))/2)
        assert jf+ell*f<=M+2e-10
    U=abs(np.vdot(H,E))**2
    X=pair(J,prod(B,H))
    if U<1-1e-10:
        R=unit(E-np.vdot(H,E)*H)
        assert X*X+pair(J,prod(B,R))**2<=L+2e-10
    p=.23
    assert pair(J,prod(C,F))**2<=((1-p)*jf+2*p)*(1-p*norm(prod(C,E))/(1+p))+2e-10
for cx in [False,True]:
    for k in range(500):
        J,F,C,E,B,H=[rnd(n,i,cx) for n,i in [(2,1),(4,1),(4,2),(4,0),(4,3),(4,0)]]
        if k%2:
            l=np.sort(rng.random(4))[::-1]
            J=unit(vector(10,2,[((j,j+4),x) for j,x in enumerate(l)]))
            M=prod(J,vector(10,2,[((8,9),1.)]))
            F=unit(M+.1*F)
            C=unit(star(prod(J,F),10,6))
        check(J,F,C,E,B,H)
    print("complex" if cx else "real",500,"passed")
