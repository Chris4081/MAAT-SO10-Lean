"""Numerical cross-checks against exterior coordinates. No numerical assertion is a proof."""
from exterior import basis,norm,unit,vec,vector,wedge,star
from itertools import combinations
import numpy as np
if not __debug__:raise RuntimeError('Assertions required')
rng=np.random.default_rng(515206)
b4=basis(10,4)
ir=np.array([(m&15).bit_count() for m in b4])
mask8=np.array([(m&15).bit_count()==2 for m in basis(10,8)])
I=ir==1
sec=np.array([(m&768).bit_count() for m in b4])
tri=list(combinations(range(6),3))
pairs=list(combinations(range(4),2))
o=np.array([tri.index(tuple(j for j in range(4) if j!=i)) for i in range(4)])
q=np.array([tri.index((i,4,5)) for i in range(4)])
sgn=np.array([1,-1,1,-1])
def stress(cx):
    wrong=rare=0
    peak=0
    for i in range(1000):
        x=np.sort(rng.dirichlet(np.ones(4)))[::-1]
        if i%2==0:
            s=rng.uniform(.1,.2);l=rng.uniform(.4,.8-s)
            x=np.array([l,.8-l,s,.2-s])
        if i%8==0:x=np.array([.4,.4,.1,.1])
        if i%19==1:x=np.array([1,0,0,0])
        L=x[0]+x[1];lam=np.sqrt(x)
        cap=1.4995+abs(L-.8)
        J=vector(10,2,[((k,k+4),z) for k,z in enumerate(lam)])
        F=unit(vec(10,4,rng,cx)*I)
        if i%8==0:
            M=np.zeros((4,20),complex)
            M[0,o[1]]=12*sgn[1];M[1,o[0]]=-12*sgn[0]
            M[:,q]=np.diag([22,22,17,17])
            if cx and i>0:M*=np.exp(1j*rng.uniform(-np.pi,np.pi,(4,1)))
            F=np.zeros(len(b4),complex);F[I]=unit(M).ravel()
        if i%8==3:
            # One complementary pair, or two pairs with independent phases.
            M=np.zeros((4,20),complex)
            w=rng.uniform(.5,1)
            M[0,0]=M[1,-1]=np.sqrt(w)
            M[2,1]=M[3,-2]=np.sqrt(1-w)
            if cx:M*=np.exp(1j*rng.uniform(-np.pi,np.pi,(4,1)))
            F=np.zeros(len(b4),complex);F[I]=unit(M).ravel()
        M=F[I].reshape(4,20)
        X=M[:,o]*sgn;Y=M[:,q]
        A,B,H=(F*(sec==k) for k in range(3))
        JF=wedge(J,F,10,2,4)
        j=norm(JF)
        Fsq=wedge(F,F,10,4,4)
        f=np.sqrt(norm(Fsq))
        if i==0:assert abs(j-5937/4585)+abs(.14*f-264/3275)<1e-12
        z=np.diag(Y)
        val=abs(lam@z)**2+((1-x[:,None]-x[None,:])*abs(Y)**2).sum()
        assert abs(norm(wedge(J,H,10,2,4))-val)<1e-12
        assert abs(norm(wedge(J,A,10,2,4))-sum(abs(lam[l]*X[k,l]-lam[k]*X[l,k])**2 for k,l in pairs))<1e-12
        # Groups of the middle sector with the fourth active axis blocked.
        G4=np.zeros((4,20),bool)
        for n in range(3):
            for m in (4,5):G4[n,tri.index((n,3,m))]=True
        P0=norm(M[G4]);Q0=norm(B)-P0
        g=lambda z:L+(z+np.sqrt(z*(z+4*L)))/2
        j1=norm(wedge(J,B,10,2,4))
        bb=wedge(B,B,10,4,4)
        assert j1<=g(x[2])*P0+g(x[3])*Q0+1e-12
        if P0>=Q0:assert norm(bb)<=4*P0*Q0+1e-12
        assert j1+.35*np.sqrt(norm(bb))<=1.4995*norm(B)+1e-12
        P=wedge(A,H,10,4,4)[mask8]
        assert np.linalg.norm(P-(X@Y.T-Y@X.T)[np.triu_indices(4,1)])<1e-12
        assert np.linalg.norm(Fsq[mask8]-2*P-wedge(B,B,10,4,4)[mask8])<1e-12
        D=rng.normal(size=(4,4))+1j*cx*rng.normal(size=(4,4))
        D=unit(D-D.T)*np.sqrt(2)
        T=D.conj()
        pair=np.vdot(D[np.triu_indices(4,1)],P)
        assert abs(pair-(X*(T@Y)).sum())<1e-12
        wrong+=int(abs(pair-(X*(D@Y)).sum())>1e-8)
        G=T.conj().T@T
        a=np.diag(G).real
        assert abs(a.sum()-2)<1e-12 and np.linalg.eigvalsh(G)[-1]<=1+1e-12
        r=245/1399
        for m in range(4):
            k=cap-1+x[m]+np.delete(x,m).min()
            inv=np.linalg.inv(k*np.eye(4)-r*G)[m,m].real
            assert inv<=(1-a[m])/k+a[m]/(k-r)+1e-12
            assert r*norm(T@Y[:,m])<=k*(norm(Y[:,m])-abs(z[m])**2)+r*k*a[m]*abs(z[m])**2/(k-r+r*a[m])+1e-12
        # Maximize the 0+2 test for this D over every complex X,Y, using conjugate X.
        S=np.zeros((16,16))
        for k,l in pairs:
            row=np.zeros((4,4));row[k,l]=lam[l];row[l,k]=-lam[k]
            S+=np.outer(row.ravel(),row.ravel())
        Q=np.diag((1-x[:,None]-x[None,:]).ravel())+np.outer(np.diag(lam).ravel(),np.diag(lam).ravel())
        R=.35*np.kron(T,np.eye(4))
        ev=np.linalg.eigvalsh(np.block([[S,R],[R.conj().T,Q]]))[-1]
        assert max(ev,j+.35*f)<=cap+1e-11
        if abs(L-.8)<1e-12:peak=max(peak,ev,j+.35*f)
        # Directional test on forms. Inner density of the normalized 2-form has
        # paired eigenvalues. Its upper spectral subspace defines the row mass.
        if f<=1e-12:continue
        D=Fsq[mask8]/f
        mat=np.zeros((4,4),complex)
        mat[np.triu_indices(4,1)]=D
        mat=mat-mat.T
        eig,U=np.linalg.eigh(mat@mat.conj().T)
        ss=max(0,eig[-1]);tt=max(0,eig[0])
        assert abs(ss+tt-1)<1e-11
        assert abs(np.vdot(D,P))<=np.sqrt(ss*norm(A)*norm(H))+1e-11
        assert abs(np.vdot(D,bb[mask8]))<=np.sqrt(ss)*norm(B)+1e-11
        K=1+np.sqrt(max(0,L*(1-L)))
        old=max(min(8/7+np.hypot(4/21,.35),K+.35),(L+K+np.hypot(L-K,.7))/2)
        assert j+.35*f/np.sqrt(ss)<=old+1e-11
        w=norm(U[:,-2:].conj().T@M)
        r0=norm(D.conj()@star(JF,10,6)[ir==2].reshape(6,15))
        if abs(ss-tt)>1e-9:
            assert f*np.sqrt(ss)<=w+1e-11 and f*np.sqrt(tt)<=1-w+1e-11
        assert r0<=tt*w+ss*(1-w)+1e-11
        if f>=.49:
            rare+=1
            assert r0<=.543+1e-11
        E=unit(vec(10,4,rng,cx)*(ir==0))
        C=unit(vec(10,4,rng,cx)*(ir==2))
        if i%3==0:C=unit(C+3*star(JF,10,6))
        CE=wedge(C,E,10,4,4)
        u=np.vdot(D,CE[mask8]).real
        assert abs(norm(2*CE+Fsq)-(4*norm(CE)+f*f+4*f*u))<1e-11
        Z=2*abs(wedge(J,wedge(C,F,10,4,4),10,2,8)[0])
        for p in (0,.295,.743,1,7):
            assert Z**2<=4*(j+p*r0)*(1-p/(1+p)*u**2)+1e-11
    assert rare>=240 and (not cx or wrong>700)
    print('complex' if cx else 'real','1000 checks, f/d >= .49:',rare,'wrong-conjugation discrepancies:',wrong,'sample max at .8:',round(peak,9))
for cx in (False,True):stress(cx)
