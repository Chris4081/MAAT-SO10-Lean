from itertools import combinations as C
import sys
import os
from pathlib import Path
repo=Path(os.environ.get("MAAT_REPO",Path(__file__).resolve().parents[3]))
sys.path.insert(0,str(repo/"tools"))
import check_fermion as F
import numpy as np
from scipy.optimize import minimize
I=[F.idx[2*i,2*i+1,2*j,2*j+1] for i,j in C(range(5),2)]
rng=np.random.default_rng(278946)
def trial(mode):
    iscx=mode%2
    ii=I if mode<2 else np.arange(210)
    size=len(ii)
    def packed(y):
        return np.r_[y.real[ii],y.imag[ii]] if iscx else y.real[ii]
    def up(v):
        x=np.zeros(210,dtype=complex)
        x[ii]=v[:size]+(1j*v[size:] if iscx else 0)
        return x
    def fun(v):
        x=up(v)
        w=np.zeros(45,complex)
        np.add.at(w,F.o,F.s*x[F.i]*x[F.j])
        U=F.single(x); T=U@U.conj().T
        g=np.zeros(210,complex)
        np.add.at(g,F.i,F.s*w[F.o]*np.conj(x[F.j]))
        return -F.norm(w),-4*packed(g),np.array([np.dot(v,v)-1,F.norm(T)-56/27]),np.stack([2*v,4*packed(F.back(T@U))])
    v=F.unit(rng.normal(size=size*(1+iscx)))
    cache=[None,None]
    def calc(z):
        if not np.array_equal(z,cache[0]):cache[:]=z.copy(),fun(z)
        return cache[1]
    result=minimize(lambda z:calc(z)[:2],v,jac=True,method='SLSQP',constraints=[dict(type='eq',fun=lambda z:calc(z)[2],jac=lambda z:calc(z)[3])],bounds=[(-1,1)]*len(v),options=dict(ftol=5e-13,maxiter=300))
    x=up(result.x)
    return -result.fun,np.linalg.norm(fun(result.x)[2]),result.success,x
if __name__=='__main__':
    for mode,n in [(0,80),(1,32),(2,8),(3,4)]:
        best=0
        values=[]
        for k in range(n):
            W,err,ok,x=trial(mode)
            if ok and err < 1e-10:
                values.append(W)
                if W>best+1e-9:
                    best=W
                    print(mode,k,W,err,'p2=',(W-2+32*7/54)/36,'spec',np.linalg.eigvalsh(F.single(x)@F.single(x).conj().T),flush=True)
                    if mode<2:print(x[I])

        print('DONE',mode,n,len(values),np.unique(np.round(values,8),return_counts=True),flush=True)
