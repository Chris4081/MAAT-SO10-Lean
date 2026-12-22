"""Numerical controls in exterior coordinates. No sample maximum is a bound."""
import numpy as np
from itertools import combinations
from exterior import basis,norm,unit,star,wedge,vector
if not __debug__:raise RuntimeError('Assertions required')
rng=np.random.default_rng(375017)
def mask(n,k):return np.array([(m&15).bit_count()==k for m in basis(10,n)])
I,T,B,C=mask(4,1),mask(8,2),mask(2,1),mask(4,2)
ext=np.array([(m&768).bit_count() for m in basis(10,4)])
four=np.array([bool(m&128) for m in basis(10,4)])
ij=np.triu_indices(4,1)
def skew(v):
    m=np.zeros((4,4),complex); m[ij]=v
    return m-m.T
def draw(shape,cx):return rng.normal(size=shape)+(1j*rng.normal(size=shape) if cx else 0)
def mixed(L):
    J=np.zeros(45,complex)
    J[B]=np.column_stack((np.diag(np.sqrt(L)),np.zeros((4,2)))).ravel()
    return J
def test(cx):
    wrong=rank=equal=0
    for i in range(1000):
        a=rng.uniform(.1,.2);b=rng.uniform(.4,.8-a)
        if i%10==0:a,b=.1,.4
        lam=np.array([b,.8-b,a,.2-a])
        J=mixed(lam)
        F=np.zeros(210,complex)
        rows=draw((4,20),cx)
        if i%10==1:rows[2:]=0
        if i%10==2:
            rows[:]=0
            rows[0,0]=rows[1,-1]=rows[2,1]=rows[3,-2]=1
        rows=np.linalg.qr(draw((4,4),cx))[0]@rows
        F[I]=unit(rows).ravel()
        H=wedge(F,F,10,4,4)[T]
        f=np.sqrt(norm(H))
        assert f>1e-10
        D=H/f
        pf=wedge(D,D,4,2,2)[0]
        phase=pf/abs(pf) if abs(pf)>1.e-10 else 1.
        polar=(D+phase*star(D,4,2))/np.sqrt(1+abs(pf))
        O=skew(polar)
        s,_,t,_=np.linalg.svd(skew(D),compute_uv=False)
        rank+=int(t<1e-9)
        equal+=int(abs(s-t)<1e-9)
        assert np.linalg.norm(O.conj().T@O-np.eye(4))<1e-9
        assert abs(np.vdot(polar,H)-f*(s+t))<1e-9
        wrong+=int(abs(np.dot(polar,H)-f*(s+t))>1.e-8)
        A,M,Z=(F*(ext==u) for u in range(3))
        JF=lambda x:norm(wedge(J,x,10,2,4))
        prod=lambda x,y:np.vdot(polar,wedge(x,y,10,4,4)[T])
        X=prod(A,Z);Y=prod(M,M)
        assert abs(2*X+Y-f*(s+t))<1.e-9
        assert abs(X)**2<=norm(A)*norm(Z)+1.e-10
        P=0.
        for r,v in enumerate(basis(10,4)):
            if ext[r]==1 and I[r] and four[r] and (v&7)&(v>>4):P+=abs(F[r])**2
        Q=norm(M)-P
        h=norm(M*four)
        assert P<=h+1e-12
        assert abs(Y)**2<=4*h*(P+Q-h)+1.e-10
        if P>=Q:assert abs(Y)**2<=4*P*Q+1.e-10
        rate=lambda z:min(4/3,8/7*(.8+2*z))
        assert JF(M)<=rate(a)*P+rate(.2-a)*Q+1e-10
        assert JF(A)<=.8*norm(A)+1e-10 and JF(Z)<=1.4*norm(Z)+1e-10
        assert JF(F)+.35*f*(s+t)<1.561+1e-10
    assert rank>=100 and equal>=100 and (not cx or wrong>960)
    print('complex' if cx else 'real','1000 tests of Pieces, rank two',rank,'equal',equal,'wrong-conjugation discrepancies',wrong)
def distinguish():
    tri=list(combinations(range(6),3))
    rows=np.zeros((4,20))
    X=np.zeros((4,4))
    X[0,1]=2;X[1,0]=-2;X[2,3]=1;X[3,2]=-1
    for i in range(4):
        rows[:,tri.index(tuple(j for j in range(4) if j!=i))]=(-1)**i*X[:,i]
        rows[i,tri.index((i,4,5))]=4
    F=np.zeros(210);F[I]=unit(rows).ravel()
    J=mixed([.4,.4,.1,.1])
    j=norm(wedge(J,F,10,2,4))
    H=wedge(F,F,10,4,4)[T]
    assert np.linalg.norm(H-np.array([16,0,0,0,0,8])/37)<1.e-12
    value=j+.35*(H[0]+H[-1]).real
    assert abs(value-283/185)<1.e-12 and value>1.4995
    assert j+.35*np.sqrt(norm(H))<1.4995
    print('explicit real example',round(value,10))
def spectral(cx):
    count=0
    for i in range(500):
        # H is in canonical external coordinates. Test real top projections
        # of COMPLEX vectors in the real Hilbert space underlying C^90.
        abc=unit(rng.uniform(.04,1,3))
        a,b,c=abc
        val,U=np.linalg.eigh([[0,c,b],[c,0,a],[b,a,0]])
        k,tt=val[2],-val[0]
        eta=vector(6,2,[((2*i,2*i+1),U[i,2]) for i in range(3)])
        z=min(U[:,2]**2)
        assert k*k<=1+2*z-3*z**2+1e-10
        H=star(vector(6,2,[((2*i,2*i+1),abc[i]) for i in range(3)]),6,2)
        J=np.zeros(45,complex);J[B]=unit(draw(24,cx))
        F=np.zeros(210,complex);F[I]=unit(draw(80,cx))
        G=star(wedge(J,F,10,2,4),10,6)[C].reshape(6,15)
        phi=np.exp(1j*rng.uniform(-np.pi,np.pi)) if cx else 1.
        def proj(X):
            v=X@eta.conj()
            return np.outer((v+star(v,4,2))/2,eta)
        X=norm(proj(phi*G))
        assert 2*X<=1-z+1e-10
        cc=unit(proj(draw((6,15),cx)))
        cc=unit(cc+rng.uniform(0,.37)*unit(draw((6,15),cx)))
        C0=np.zeros(210,complex);C0[C]=cc.ravel()
        q=np.vdot(H,wedge(C0,C0,10,4,4)[mask(8,4)]).real
        L=norm(proj(cc))
        assert q<=k*L+tt*(1-L)+1e-10
        if q>=1.0396:
            count+=1
            assert L>=.746-1e-10 and X<=.5-.0792+.0792*(2*L-1)+1e-10
            assert 2*np.sqrt(.03556)*np.vdot(phi*G,cc).real<=.096*norm(G)+.144*.4597664+.03556*(.746/.24+.254/.096)+1e-10
    assert count>20
    print('complex' if cx else 'real','500 spectral tests, q >= 1.0396:',count)
distinguish()
for cx in [False,True]:test(cx);spectral(cx)
