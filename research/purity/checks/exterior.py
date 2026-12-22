"""Small exterior algebra via bit masks and elementary creation/annihilation."""
from itertools import combinations
from functools import lru_cache
import numpy as np
if not __debug__:raise RuntimeError('Assertions required')
norm=lambda z:np.vdot(z,z).real
def unit(z):return z/np.sqrt(norm(z))
def mask(I):return sum(1<<int(i) for i in I)
@lru_cache(None)
def basis(d,n):return tuple(mask(I) for I in combinations(range(d),n))
@lru_cache(None)
def indices(d,n):return {m:i for i,m in enumerate(basis(d,n))}
def sign(a,b):
    s=1
    while a:
        i=a&-a
        if (b&(i-1)).bit_count()%2:s=-s
        a-=i
    return s
@lru_cache(None)
def incidence(d,k,n):
    u,v,w,s=[],[],[],[]
    for h,m in enumerate(basis(d,n)):
        for I in combinations([i for i in range(d) if m>>i&1],k):
            a=mask(I);b=m^a
            u.append(indices(d,k)[a]);v.append(indices(d,n-k)[b]);w.append(h);s.append(sign(a,b))
    return tuple(map(np.array,(u,v,w,s)))
def flat(x,d,n,k):
    i,j,h,s=incidence(d,k,n)
    out=np.zeros((len(basis(d,k)),len(basis(d,n-k))),complex)
    out[i,j]=s*x[h]
    return out
def rdm(x,d,n,k=1):
    f=flat(x,d,n,k)
    return f@f.conj().T
def delta(x,d,n):return n*norm(x)**2-norm(rdm(x,d,n))
def wedge(x,z,d,n,k):
    i,j,h,s=incidence(d,n,n+k)
    w=np.zeros(len(basis(d,n+k)),complex)
    np.add.at(w,h,s*x[i]*z[j])
    return w
def star(x,d,n):
    y=np.zeros_like(x,dtype=complex)
    for i,a in enumerate(basis(d,n)):
        b=((1<<d)-1)^a
        y[indices(d,d-n)[b]]=sign(a,b)*np.conj(x[i])
    return y
def split(x,d,n,l):
    a=np.zeros(len(basis(d-1,n)),complex);b=np.zeros(len(basis(d-1,n-1)),complex)
    for v,z in zip(basis(d,n),x):
        u=(v&((1<<l)-1))|((v>>(l+1))<<l)
        if v>>l&1:b[indices(d-1,n-1)[u]]=sign(1<<l,v)*z
        else:a[indices(d-1,n)[u]]=z
    return a,b
def orbit(x,d,n,U):
    A=np.array(list(combinations(range(d),n)))
    return np.linalg.det(U[A[:,None,:,None],A[None,:,None,:]])@x
def normal(x,d,n):
    t,U=np.linalg.eigh(rdm(x,d,n))
    return orbit(x,d,n,U[:,::-1].conj().T)
def vec(d,n,rng,cx=True):
    m=len(basis(d,n))
    return unit(rng.normal(size=m)+(1j*rng.normal(size=m) if cx else 0))
def vector(d,n,pairs):
    x=np.zeros(len(basis(d,n)),complex)
    for I,z in pairs:x[indices(d,n)[mask(I)]]=z
    return x
def lift(T):
    d=len(T)
    L=np.zeros((len(basis(d,2)),)*2,complex)
    for a,(i,j) in enumerate(combinations(range(d),2)):
        for b,(k,l) in enumerate(combinations(range(d),2)):
            L[a,b]=(j==l)*T[i,k]+(i==k)*T[j,l]-(j==k)*T[i,l]-(i==l)*T[j,k]
    return L
