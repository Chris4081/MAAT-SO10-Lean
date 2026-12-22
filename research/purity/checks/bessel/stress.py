"""Audit signed exterior incidences and search for violations in real/complex coordinates."""
from exterior import *
from collections import Counter
from scipy.optimize import brentq
if not __debug__:raise RuntimeError('Assertions required')
rng=np.random.default_rng(413922)
ix={k:np.array([(m&15).bit_count() for m in basis(10,k)]) for k in (2,4,8)}
ct=Counter()
def check(k,s):
    assert np.isfinite(s) and s >= -3e-10,(k,s)
    ct[k]+=1
def eq(x,y):
    assert np.max(np.abs(x-y))<3e-10,(x,y)
def rnd(k,n,cx):return unit(vec(10,k,rng,cx)*(ix[k]==n))
def prod(x,y):return wedge(x,y,10,4,4)
def jx(j,x):return wedge(j,x,10,2,4)
def pair(j,y):return abs(wedge(j,y,10,2,8)[0])
def mat(F):return F[ix[4]==1].reshape(4,20)
def form(M):
    x=np.zeros(210,complex);x[ix[4]==1]=M.ravel()
    return x
def power(U):
    A=np.array(list(combinations(range(6),3)))
    return np.linalg.det(U[A[:,None,:,None],A[None,:,None,:]])
tri=list(combinations(range(6),3))
ex=np.array([sum(j>=4 for j in c) for c in tri])
G=np.array([[ex[t]==1 and i in S and 3 in S and i!=3 for t,S in enumerate(tri)] for i in range(4)])
def incidence_check():
    # Build predicted signed polynomial of the middle product, compare to literal wedge.
    rows={}
    for i in range(4):
        for t,S in enumerate(tri):
            if ex[t]!=1:continue
            u=mask([i]+[j+4 for j in S])
            for k in range(4):
                v=mask([k,k+4])
                if not u&v:rows.setdefault(u|v,{})[(i,t,k)]=sign(v,u)
    assert Counter(map(len,rows.values()))=={1:24,2:24}
    for terms in rows.values():
        if len(terms)==1:
            i,t,k=next(iter(terms));assert i not in tri[t]
        else:
            (i,t,k),(j,r,l)=terms
            assert k==j and l==i and i in tri[t] and j in tri[r]
            h=set(tri[t])-{i}
            assert h==set(tri[r])-{j}
            assert terms[i,t,k]*terms[j,r,l]==(-1)**sum((q<i)+(q<j) for q in h)
            assert G[i,t]==G[j,r]
    pairs=[]
    for t,S in enumerate(tri):
        if ex[t]==1 and 3 in S:
            r=tri.index(tuple(sorted(set(range(6))-set(S))))
            assert ex[r]==1 and 3 not in tri[r]
            pairs.append((t,r))
    assert len(pairs)==6 and len(set(sum(pairs,())))==12 and G.sum()==6
    print('Exact F1 incidences: 48 inputs, 24 singles, 24 two-term outputs, 6 complementary pairs')
incidence_check()
def svd(J,F):
    U,l,Vh=np.linalg.svd(J[ix[2]==1].reshape(4,6))
    M=U.conj().T@mat(F)@power(Vh.conj()).T
    jj=vector(10,2,[((i,i+4),z) for i,z in enumerate(l)])
    assert abs(norm(l)-1)<1e-10
    check_frame(l,jj,M,J,F)
def check_frame(l,jj,M,J,F):
    F0,F1,F2=[form(M*(ex==i)) for i in range(3)]
    u,w,t=map(norm,[F0,F1,F2])
    A=norm(l[:2]);K=1+np.sqrt(max(0,A*(1-A)))
    a,b=[min(4/3,8/7*(A+2*z*z)) for z in l[2:]]
    H=form(M*G);p=norm(H);q=norm(F1-H)
    eq(w,p+q);eq(u+w+t,1.)
    x,y,z=[norm(jx(jj,X)) for X in (F0,F1,F2)]
    j=norm(jx(J,F));f=np.sqrt(norm(prod(F,F)))
    eq(x+y+z,j);eq(norm(prod(F0+F1+F2,F0+F1+F2)),f*f)
    check('0',A*u-x);check('2',K*t-z)
    eq(prod(H,H),0)
    eq(y,norm(jx(jj,H))+norm(jx(jj,F1-H)))
    check('A',a*p-norm(jx(jj,H)));check('B',b*q-norm(jx(jj,F1-H)))
    check('A+B',16/7-a-b)
    T=form(M*np.array([3 in S for S in tri])*(ex==1))
    R=norm(T-H);eq(norm(T),p+R);eq(norm(F1-T),q-R)
    eq(2*prod(T,F1-T),prod(F1,F1))
    cross=norm(prod(F1,F1))
    check('complement',4*norm(T)*norm(F1-T)-cross)
    if p>q:check('strict_P',4*p*q-cross)
    for ell in (0.,.03,.2,.3,.7,1.,10.,10**rng.uniform(-5,3)):
        D=8/7+np.hypot(4/21,ell)
        bound=max(min(D,K+ell),(A+K+np.hypot(A-K,2*ell))/2)
        check('support',bound-j-ell*f)
    check('line',1.7175-.298*A-j-.2*f)
def field(X):
    B,C,F,E=[X*(ix[4]==k) for k in [3,2,1,0]]
    out=prod(X,X);J=star(unit(out*(ix[8]==3)),10,8)
    H=np.zeros(210,complex);H[ix[4]==0]=unit(out[ix[8]==4])
    D=unit(E-np.vdot(H,E)*H)
    x,w=[pair(J,prod(B,A))**2 for A in [H,D]]
    L=norm(np.linalg.svd(J[ix[2]==1].reshape(4,6),compute_uv=False)[:2])
    check('bessel',L*norm(B)-x-w)
    check('BH',norm(prod(B,H))-x)
    eq(pair(J,out),np.sqrt(norm(out[ix[8]==3])))
    Z=pair(J,prod(C,F))**2/(norm(C)*norm(F))
    j=norm(jx(J,F))/norm(F);s=norm(prod(C,E))/(norm(C)*norm(E))
    for p in (0.,.17,.23,.5,1.):
        check('weighted',((1-p)*j+2*p)*(1-p*s/(1+p))-Z)
    svd(J,unit(F))
def main():
    A=vector(10,4,[((0,1,2,3),1)])
    for cx in (False,True):
        for i in range(100):
            z=vec(10,4,rng,cx)
            k=brentq(lambda q:norm(rdm(unit(z+q*A),10,4))-56/27,0,10,xtol=1.e-14)
            X=normal(unit(z+k*A),10,4)
            eq(norm(rdm(X,10,4)),56/27)
            field(X)
            svd(rnd(2,1,cx),rnd(4,1,cx))
            # Deliberately target P>Q at every rank. Keep the designated singular basis.
            l=unit(np.sort(rng.random(4))[::-1]*(np.arange(4)<=i%4))
            jj=vector(10,2,[((i,i+4),v) for i,v in enumerate(l)])
            M=mat(rnd(4,1,cx))
            M=unit(M*G+10**rng.uniform(-6,-1)*M)
            check_frame(l,jj,M,jj,form(M))
    # Equality control with P/Q=4. Conjugation of the second phase is not imposed.
    J=unit(vector(10,2,[((i,i+4),1.) for i in range(3)]))
    F=unit(vector(10,4,[((0,4,7,8),2j),((1,5,6,9),1.)]))
    eq(norm(prod(F,F)),.64)
    check_frame(np.array([1.,1.,1.,0.])/np.sqrt(3),J,mat(F),J,F)
    # Negative control: using the wrong conjugation in the complex SVD.
    bad=0
    for _ in range(32):
        J,F=rnd(2,1,True),rnd(4,1,True)
        U,l,Vh=np.linalg.svd(J[ix[2]==1].reshape(4,6))
        M=U.conj().T@mat(F)@power(Vh).T
        jj=vector(10,2,[((i,i+4),z) for i,z in enumerate(l)])
        bad+=abs(norm(jx(jj,form(M)))-norm(jx(J,F)))>1e-7
    print('Wrong-conjugation controls detected',bad,'of 32')
    assert bad>=30
    print('200 full states at fixed p1, 200 free pairs J,F, 200 targeted, 1 equality')
    print(sorted(ct.items()))
if __name__=='__main__':main()
