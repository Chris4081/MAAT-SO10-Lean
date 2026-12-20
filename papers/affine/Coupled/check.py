"""Independent coordinate tests. The optimizations look for violations, not proofs."""
import os,sys
from itertools import combinations as choose
from pathlib import Path
from math import sqrt
import numpy as np
from scipy.optimize import minimize
if not __debug__:
    raise RuntimeError("Enable assertions")
repo=Path(os.environ.get("MAAT_REPO",Path(__file__).resolve().parents[3]))
sys.path.insert(0,str(repo/"tools"))
import check_fermion as F
rng=np.random.default_rng(342189)
k=np.array([sum(j<4 for j in v) for v in F.basis])
g=np.array([sum(j<4 for j in v) for v in F.eight])
n=F.norm
dot=np.vdot
def wedge(x,y):
    result=np.zeros(45,complex)
    np.add.at(result,F.o,F.s*x[F.i]*y[F.j])
    return result
def pieces(x): return [x*(k==j) for j in [4,3,2,1,0]]
def draw(c):return rng.normal(size=210)+(1j*rng.normal(size=210) if c else 0)
ext=list(range(4,10))
I=list(choose(ext,4))
Uidx=np.array([[F.idx[tuple(t)+(i,)] for i in ext] for t in choose(range(4),3)])
Hidx=np.array([F.eight[tuple(range(4))+t] for t in I])
Eidx=np.array([F.idx[t] for t in I])
def contract(u,H):
    v=np.zeros(20,complex)
    for ind,t in enumerate(choose(ext,3)):
        for i in set(ext)-set(t):
            v[ind]+=F.sign((i,),t)*np.conj(u[i-4])*H[I.index(tuple(sorted((*t,i))))]
    return v
def put(u,H):
    return np.array([sum((-1)**j*u[i-4]*H[I.index(t[:j]+t[j+1:])] for j,i in enumerate(t))
                     for t in choose(ext,5)])
def complement(H):
    J=np.zeros((6,6),complex)
    for i,j in choose(ext,2):
        t=tuple(sorted(set(ext)-{i,j}))
        J[i-4,j-4]=F.sign((i,j),t)*np.conj(H[I.index(t)])
    return J-J.T
def verify(x):
    A,B,C,D,E=pieces(x)
    a,b,c,d,e=map(n,[A,B,C,D,E])
    Y=wedge(x,x)
    core=Y*(g==4)
    band=Y*(g==3)
    low=Y*(g==2)
    M,Z,G=map(n,[core,band,low])
    assert abs(n(Y)-M-Z-G)<1e-10
    assert n(core-2*wedge(A,E)-2*wedge(B,D)-wedge(C,C))<1e-20
    assert n(band-2*wedge(B,E)-2*wedge(C,D))<1e-20
    assert n(low-2*wedge(C,E)-wedge(D,D))<1e-20
    assert n(wedge(D,D))<=d*d+1e-10
    assert 4*n(wedge(C,D))<=6*c*d+1e-10
    L=4*a+3*b+2*c+d
    assert sqrt(M)+.18*sqrt(Z)<=2.007-.3745*L+1e-10
    assert sqrt(M)+.36*sqrt(Z)<=2.378-.4821*L+1e-10
    if M<1e-18:return 0,0
    phase=np.conj(A[0])/abs(A[0]) if a>0 else 1
    H=core[Hidx]*phase/sqrt(M)
    Ep=np.zeros_like(E,dtype=complex)
    Ep[Eidx]=dot(H,E[Eidx])*H
    Er=E-Ep
    U,R=n(Ep),n(Er)
    assert abs(dot(Er[Eidx],H))<1e-10
    assert abs(abs(dot(2*wedge(A,E),core))**2-4*a*U*M)<1e-10
    h=sum(n(contract(u,H)) for u in x[Uidx])
    loss=sum(n(put(u,H)) for u in x[Uidx])
    err=abs(h+loss-b)
    assert err<1e-10
    assert abs(U+R-e)<1e-10
    p=dot(2*wedge(B,D),core)
    q=dot(2*wedge(B,Ep),band)
    r=dot(2*wedge(B,Er),band)
    assert abs(n(wedge(B,Ep))-U*loss)<1e-10
    assert abs(p)**2<=4*d*M*h+1e-10
    assert abs(q)**2<=4*U*Z*(b-h)+1e-10
    assert abs(r)**2<=4*b*R*Z+1e-10
    assert R*abs(q)**2+U*abs(r)**2<=4*U*R*b*Z+1e-10
    assert abs(p+q)**2<=4*b*(d*M+U*Z)+1e-10
    for t,D,ell in ((.18,2.007,.3745),(.36,2.378,.4821)):
        joint=2*sqrt(a*U)+2*sqrt(b*(d+t*t*U))+2*c/sqrt(3)+2*t*sqrt(b*R)+t*sqrt(6*c*d)
        assert sqrt(M)+t*sqrt(Z)<=joint+1e-10
        assert joint<=D-ell*L+1e-10
    tau=np.linalg.svd(complement(H),compute_uv=False)[-1]**2
    assert 2*tau*b-1e-10<=h<=b*(1-tau)+1e-10
    if c>1e-9:
        rho=abs(dot(wedge(C,C),core))/(sqrt(M)*c)
        assert max(0,rho**3-rho)**2<=tau*(1-tau)**2+1e-10
    return err,abs((p+q)**2/(4*b*(d*M+U*Z))) if b*(d*M+U*Z)>1e-12 else 0
def target(v):
    x=v[:210]+1j*v[210:]
    C=x*(k==2); D=x*(k==1)
    c=n(C);d=n(D)
    y=wedge(C,D)
    t=n(y)
    a=np.zeros(210,complex)
    np.add.at(a,F.i,F.s*y[F.o]*np.conj(x[F.j]))
    a*=((k==1)|(k==2))
    a=8/(c*d)*(a-t*(C/c+D/d))
    return -4*t/(c*d),-np.r_[a.real,a.imag]
print("Seed 342189. Testing projections onto complex spans and absolute values.")
C=np.zeros(210,complex)
D=C.copy()
for i in range(4):D[F.idx[i,i+4,8,9]]=1
for i,j in choose(range(4),2):C[F.idx[i,j,i+4,j+4]]=1
assert n(C)==6 and n(D)==4 and n(wedge(C,D))==36
print("Integer equality check for CF: c,d,||CF||^2, ratio",n(C),n(D),n(wedge(C,D)),4*n(wedge(C,D))/(n(C)*n(D)))
verify(F.unit(C+D))
for cx in [False,True]:
    stats=[]
    for j in range(512):
        x=draw(cx)*10**rng.uniform(-1.5,1.5,size=5)[k]
        stats.append(verify(F.unit(x)))
    vals=[]
    for i in range(24):
        x=F.unit(draw(cx)*((k==2)|(k==1)))
        v=np.r_[x.real,x.imag]
        if i==0:
            t=rng.normal(size=420)
            assert abs((target(v+1e-6*t)[0]-target(v-1e-6*t)[0])/2e-6-target(v)[1]@t)<1e-6
        res=minimize(target,v,jac=True,method="L-BFGS-B",options=dict(maxiter=400,ftol=1e-14,gtol=1e-10))
        vals.append((-res.fun,res.success))
        assert -res.fun<=6+1e-10
        verify(F.unit(res.x[:210]+1j*res.x[210:]))
    print("complex" if cx else "real","direct tests",len(stats),"worst complement error",max(t[0] for t in stats),
          "max joint ratio",max(t[1] for t in stats),"CF ascents",len(vals),"converged",sum(int(z[1]) for z in vals),"minimum",min(z[0] for z in vals),"best",max(z[0] for z in vals))
# Wrong-adjoint negative control
u=draw(True)[:6]
H=draw(True)[:15]
bad=abs(n(contract(u.conj(),H))+n(put(u,H))-n(u)*n(H))
assert bad>1e-6
print("Deliberately omitted conjugation, absolute error",bad)
print("All coordinate checks passed. No state was inferred from scalar data.")
