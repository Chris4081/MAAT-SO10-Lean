"""Finite integer certificate for the SO(10) four-form channels.
Only Python integers are used for sparse products, and SymPy rationals for
the 4 by 4 systems. This independent arithmetic check is from the symmetry
note v0.1, checks/channels.py. Its output is never imported into Lean.
"""
from functools import lru_cache
from itertools import combinations as choose
from math import comb, prod
import sympy as sp

def masks(points,k):
    return [sum(1<<j for j in c) for c in choose(points,k)]
def bits(i):
    return [k for k in range(10) if (i>>k)&1]
@lru_cache(None)
def pairs(i):
    return masks(bits(i),2)
@lru_cache(None)
def sign(a,b):
    return (-1)**sum(i>j for i in bits(a) for j in bits(b))
def gamma(i,j):
    """U''[e_i,e_j] = gamma(i,j) e_(i xor j) in mask notation."""
    a=i&j
    if a.bit_count()!=2:
        return 0
    b=i^a
    c=j^a
    return sign(a,b)*sign(a,c)*sign(b,c)
forms=masks(range(10),4)
tags=[(-4,6),(0,6),(2,-6),(6,-6),(6,6),(12,-6),(14,6),(16,36),(24,6)]
def basis(n):
    k=(1<<n)-1
    return [(i,i^k) for i in forms if i<=(i^k) and (i^k).bit_count()==4]

def operators(n):
    """One block for each mask size. Entries index unordered pairs.
    All off-diagonal basis vectors within a block have equal norm."""
    base=basis(n)
    index={t:i for i,t in enumerate(base)}
    R,L=[sp.MutableSparseMatrix.zeros(len(base),len(base)) for _ in range(2)]
    for p,(i,j) in enumerate(base):
        for a in pairs(i):
            for b in pairs(j):
                c=i^a
                d=j^b
                if b&c or a&d:
                    continue
                q=index[tuple(sorted((b|c,a|d)))]
                R[p,q]+=sign(a,c)*sign(b,d)*sign(b,c)*sign(a,d)
        for a,b in choose(range(10),2):
            h=(1<<a)|(1<<b)
            if (i&h).bit_count()==1 and (j&h).bit_count()==1:
                q=index[tuple(sorted((i^h,j^h)))]
                def sg(i):
                    return (-1)**(sum(a<l<b for l in bits(i))+((i>>a)&1))
                L[p,q]+=sg(i)*sg(j)
    assert L.T==L and R.T==R and L*R==R*L
    return L,R

def decompose(n):
    """Exact simultaneous projectors by Lagrange interpolation."""
    L,R=operators(n)
    I=sp.SparseMatrix.eye(L.rows)
    result={}
    for r in sorted(set(q for l,q in tags)):
        pr=prod(((R-u*I)/(r-u) for u in set(q for l,q in tags if q!=r)),start=I)
        for l in [a for a,t in tags if t==r]:
            P=pr
            for u,t in tags:
                if t==r and u!=l:
                    P=P*(L-u*I)/(l-u)
            assert R*P==r*P and L*P==l*P and P==P.T
            assert P.trace().is_Integer
            result[l,r]=P
    assert sum(result.values(),sp.zeros(L.rows))==I
    # Symmetry, distinct joint eigenvalues and the resolution of I
    # already imply both idempotence and mutual orthogonality.
    return result

def verify():
    dims={t:0 for t in tags}
    probes={t:sp.zeros(4,1) for t in tags}
    matrices={}
    for n in range(0,9,2):
        ps=decompose(n)
        matrices[n]=ps
        for tag,H in ps.items():
            dims[tag]+=comb(10,n)*H.trace()
            if n==0:
                probes[tag][0]=H[0,0]
                for col,out in enumerate([2,3,4],1):
                    q=next(p for p,(u,v) in enumerate(basis(0)) if (u^15).bit_count()==out*2)
                    probes[tag][col]=2*H[0,0]+2*H[0,q]
            elif n>=4:
                # The off-diagonal part of xx has norm squared 2.
                probes[tag][n//2-1]+=2*H[0,0]
        v=sp.Matrix([gamma(i,j) for i,j in basis(n)])
        assert v.dot(v)==(45 if n==4 else 0)
        if n==4:
            assert ps[12,-6]==v*v.T/45
        else:
            assert ps[12,-6].is_zero_matrix
    assert tuple(dims[t] for t in tags)==(8910,4125,5940,2100,770,210,54,45,1)
    assert sum(dims.values())==22155==210*211//2
    table=sp.Matrix.hstack(probes[2,-6],probes[6,-6],probes[16,36])
    assert table[0,:]==sp.zeros(1,3)
    H=table[1:,:]
    assert H.det()==-sp.Rational(2,525)
    p=H.inv()*sp.Matrix([8,12,12])
    u=H.inv()*sp.Matrix([1,0,0])
    assert list(p)==[10,18,10] and 4*u==sp.Matrix([-15,45,300])
    assert probes[12,-6]==sp.Matrix([0,sp.Rational(2,45),0,0])
    print("Joint ranks (L,R,dimension):", [(l,r,int(dims[l,r])) for l,r in tags])
    print("Three columns on four probes:",table)
    print("det =",H.det()," P =",list(p)," U^2 =",list(u))
    return matrices
if __name__=='__main__':
    if not __debug__: raise RuntimeError("Enable assertions")
    verify()
