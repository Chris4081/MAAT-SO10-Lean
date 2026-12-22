"""Exploratory falsification of the SVD sectors, pairing and common mixed test.
In addition to full exterior products, build each grouped pair output explicitly.
Complex coefficients use a bilinear product and an antilinear Hodge star.
"""
from exterior import *
from scipy.optimize import brentq
from collections import Counter
if not __debug__: raise RuntimeError("Enable assertions")
rng=np.random.default_rng(20261222)
ix={k:np.array([(m&15).bit_count() for m in basis(10,k)]) for k in (2,4,8)}
ct=Counter()
mins={}
def chk(key,s):
    assert np.isfinite(s) and s >= -2e-10,(key,s)
    ct[key]+=1;mins[key]=min(s,mins.get(key,1.e20))
def eq(x,y):
    assert np.max(np.abs(x-y))<2e-10,(x,y)
def rnd(k,n,cx):return unit(vec(10,k,rng,cx)*(ix[k]==n))
def w(x,y):return wedge(x,y,10,4,4)
def jx(j,x):return wedge(j,x,10,2,2 if len(x)==45 else 4)
def pair(j,y):return abs(wedge(j,y,10,2,8)[0])
def sub(k,ls):return unit(vector(10,k,[(z,1.) for z in ls]))
def fam(s,K):
    # Stationary p for the continuous upper envelope on [0,1].
    p=np.clip(np.sqrt(max(0,2*(K-1)*s)/max(1e-25,(2-K)*(1-s)))-1,0.,1.)
    return ((1-p)*K+2*p)*(1-p*s/(1+p))
def columns(X):
    return X[ix[4]==1].reshape(4,20)
def fromrows(X):
    x=np.zeros(210,complex);x[ix[4]==1]=X.ravel()
    return x
def power(U,k):
    A=np.array(list(combinations(range(6),k)))
    return np.linalg.det(U[A[:,None,:,None],A[None,:,None,:]])
tri=list(combinations(range(6),3))
secs=np.array([sum(j>=4 for j in c) for c in tri])
def sectors(J,F):
    # The second factor acts by transpose, not adjoint.
    u,l,vh=np.linalg.svd(J[ix[2]==1].reshape(4,6))
    M=u.conj().T@columns(F)@power(vh.conj(),3).T
    jj=vector(10,2,[((i,i+4),z) for i,z in enumerate(l)])
    H=[fromrows(M*(secs==i)) for i in range(3)]
    u0,w0,t0=map(norm,H)
    eq(u0+w0+t0,norm(F))
    eq(norm(jx(J,F)),sum(norm(jx(jj,X)) for X in H))
    eq(w(sum(H),sum(H)),2*w(H[0],H[2])+w(H[1],H[1]))
    eq(norm(w(F,F)),norm(w(sum(H),sum(H))))
    # In ascending order e_i outer_triple e_j outer_single, moving e_j left adds -1.
    X=np.column_stack([(-1)**i*M[:,tri.index(tuple(j for j in range(4) if j!=i))] for i in range(4)])
    Y=np.column_stack([M[:,tri.index((i,4,5))] for i in range(4)])
    A=X@Y.T-Y@X.T
    eq(w(H[0],H[2])[ix[8]==2],np.array([A[i,j] for i,j in combinations(range(4),2)]))
    chk('complement',u0*t0-norm(w(H[0],H[2])))
    chk('square1',w0*w0-norm(w(H[1],H[1])))
    sums=np.zeros(3);count=np.zeros((3,2),int)
    for k in range(3):
        for ext in combinations([4,5],k):
            for blocked in combinations(range(4),2-k):
                V=[i for i in range(4) if i not in blocked]
                z={i:(-1)**sum(j<i for j in blocked)*M[i,tri.index(tuple(sorted((*blocked,i,*ext))))] for i in V}
                count[k,1]+=len(V)
                sums[k]+=sum(abs(l[i]*z[j]+l[j]*z[i])**2 for i,j in combinations(V,2))
    for i in range(4):
        for j,S in enumerate(tri):
            if i in S:continue
            k=secs[j];count[k,0]+=1
            sums[k]+=abs(M[i,j])**2*sum(l[a]**2 for a in range(4) if a!=i and a not in S)
    eq(count,np.array([[4,12],[24,24],[12,4]]))
    for i,cap in enumerate([1.,4/3,1.5]):
        eq(sums[i],norm(jx(jj,H[i])))
        chk('sector '+str(i),cap*norm(H[i])-sums[i])
    return norm(l[:2])
def test(J,F,C,E,B):
    L=sectors(J,F)
    f=np.sqrt(norm(w(F,F)))
    k0=1.5-f*f/8
    # maximize l*f-r in the analytic support family
    loss=(1-np.sqrt(max(0,1-f*f)))/4 if f<=.8 else f/3-1/6
    k=min(1.5-loss,1+np.sqrt(max(0,(1-f*f)/2)))
    route=1+np.sqrt(max(0,L*(1-L)))
    chk('JE',L-norm(jx(J,E)))
    jj=norm(jx(J,F))
    chk('product',k0-jj)
    chk('sharper',k-jj)
    chk('same J',route-jj)
    s=norm(w(C,E))
    Z=pair(J,w(C,F))
    chk('family CF',fam(s,k)-norm(w(C,F)))
    chk('family JCF',fam(s,min(k,route))-Z**2)
    chk('JBE',L-pair(J,w(B,E))**2)
def whole(x):
    A,B,C,F,E=[x*(ix[4]==k) for k in [4,3,2,1,0]]
    Y=w(x,x); H=unit(Y*(ix[8]==4))
    P=unit(Y*(ix[8]==3))
    J=star(P,10,8)
    v=np.sqrt(norm(Y[ix[8]==3]))
    eq(v,pair(J,Y))
    test(J,unit(F),unit(C),unit(E),unit(B))
    b,c,d,e=map(norm,[B,C,F,E])
    a=H[ix[8]==4]
    r=E[ix[4]==0]-np.vdot(a,E[ix[4]==0])*a
    U=e-norm(r);R=norm(r)
    T=rdm(a,6,4)
    h=sum(np.vdot(row,T@row).real for row in B[ix[4]==3].reshape(4,6))
    L=norm(np.linalg.svd(J[ix[2]==1].reshape(4,6),compute_uv=False)[:2])
    s=norm(w(C,E))/(c*e)
    k=min(1+np.sqrt(max(0,L*(1-L))),1.5-norm(w(F,F))/(8*d*d))
    chk('shared total',2*min(np.sqrt(b*e*L),np.sqrt(max(0,(b-h)*U))+np.sqrt(b*R*L))+2*np.sqrt(c*d*fam(s,k))-v)
    return 58+27*norm(Y)
def main():
    F0=sub(4,[(0,4,5,6)]);F2=sub(4,[(1,7,8,9)])
    eq(norm(w(F0,F2)),1.)
    for k in range(3):
        J=sub(2,[(i,i+4) for i in range(k+2)])
        F=jx(J,sub(2,[(6+k,7+k)]))
        eq(norm(jx(J,F)),[1.,4/3,1.5][k])
        sectors(J,F)
    print("Sharp constants verified: complement 1, three sectors 1, 4/3, 3/2")
    A=sub(4,[(0,1,2,3)])
    for cx in (False,True):
        vals=[]
        for i in range(100):
            C,E,B=rnd(4,2,cx),rnd(4,0,cx),rnd(4,3,cx)
            U=rnd(2,1,cx)
            test(U,rnd(4,1,cx),C,E,B)
            rank=1+i%4
            J=sub(2,[(i,i+4) for i in range(rank)])
            F=jx(J,sub(2,[(8,9)]))
            eps=10**rng.uniform(-7,-.05)
            G=unit(F+eps*rnd(4,1,cx))
            test(J,G,unit(star(jx(J,G),10,6)),E,B)
            z=vec(10,4,rng,cx)
            u=brentq(lambda q:norm(rdm(unit(z+q*A),10,4))-56/27,0,10,xtol=1.e-14)
            x=normal(unit(z+u*A),10,4)
            eq(norm(rdm(x,10,4)),56/27)
            vals.append(whole(x))
        print('complex' if cx else 'real',len(vals),'states at fixed p1, largest sampled 972p2',format(max(vals),'.9g'))
    for k in sorted(ct):print(k,ct[k],format(mins[k],'.7g'))
if __name__=='__main__':main()
