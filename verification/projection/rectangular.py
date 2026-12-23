"""Independent determinant/trace tests, with fixed seed and one exact Pluecker test.
Run with ordinary python. No numerical outcome is used by Lean.
"""
from itertools import combinations
from math import asin, acos, sqrt, prod
import sympy as sp
import numpy as np

if not __debug__:
    raise RuntimeError("Enable assertions")


def minors(x, weights):
    n = x.rows
    return sum(prod(weights[j] for j in c) * x[:, [2*j+k for j in c for k in (0, 1)]].det()
               for c in combinations(range(len(weights)), n//2))


def exact():
    I = sp.eye(6)
    U = I[:4, :]
    U[3, 3:5] = sp.Matrix([[sp.Rational(3,5), sp.Rational(4,5)]])
    x = [sp.Rational(i,10) for i in range(1,5)]
    def cofs(F, d):
        C = sp.zeros(*F.shape)
        for i in range(F.rows):
            for j in range(F.cols):
                H = F.copy()
                H[i,:] = I[j,:]
                C[i,j] = minors(H, d)
        return C
    # Positive level, same left Gram, genuinely different derivative norms.
    pairs = []
    for frame in [U, U[[2,3,0,1],:]]:
        F = sp.diag(*map(sp.sqrt,x))*frame
        assert F * F.T == sp.diag(*x)
        q2 = 16*minors(F, (1,1,1))**2
        g2 = 16*sum(c*c for c in cofs(F,(1,1,1))) - 16*q2
        pairs.append((q2, g2))
    assert pairs[0][0] == pairs[1][0] and pairs[0][1] != pairs[1][1]
    print('Equal left Gram and level, different squared gradients',pairs)
    # A null block can be included as an independent fair sign.
    W = I[[0,1,4,5],:]
    for e in (-1,1):
        assert minors(W,(1,1,e)) == e and cofs(W,(1,1,e)) == e*W
    assert cofs(W,(1,1,0)) == sp.zeros(4,6)
    # 24 independent first partials, ruling out linear factorization through 16 inputs.
    vectors = []
    for i in range(4):
        for j in range(6):
            other = [(j//2+1)%3]
            H = I[[j^1,2*other[0],2*other[0]+1],:].row_insert(i, sp.zeros(1,6))
            vectors.append(list(cofs(H,(3,2,1))))
    assert sp.Matrix(vectors).rank() == 24
    print('Signed cancellation and essential dimension 24 verified exactly.')
    # The bilinear and Hermitian products differ already for a phased row.
    F = sp.diag(1,sp.I)/sp.sqrt(2)
    J = sp.Matrix([[0,1],[-1,0]])
    assert F*J*F.T == sp.I*J/2
    assert F*J*F.H != -(F*J*F.H).T


def theta(s,n):
    lo, hi = 0., 1/n
    for _ in range(65):
        u=(lo+hi)/2
        if u*(1-u)**(n-1) < s*s:
            lo=u
        else:
            hi=u
    return asin(sqrt((lo+hi)/2))


def test():
    # The trace route is distinct from explicit single-row replacements.
    rng=np.random.default_rng(726481)
    norm=np.linalg.norm
    errors=np.zeros(4)
    count=0
    for is_complex in (False, True):
        def normal(n,m):
            X=rng.normal(size=(n,m))
            return X+1j*rng.normal(size=(n,m)) if is_complex else X
        for n in (2,4,6,8):
            r=n//2
            for extra in (0,1,3):
                h=r+extra
                m=2*h+1
                V=np.linalg.qr(normal(m,m))[0][:,:2*h]
                d=np.linspace(4.,.25,h)
                if extra:
                    d[r]=d[r-1]
                D=V@np.kron(np.diag(d),[[0.,1.],[-1.,0.]])@V.T
                M=prod(d[:r])
                A=M*2**r/(n-1)**((n-1)/2)
                Q=M/r**r
                def value(F):
                    return sqrt(abs(np.linalg.det(2*F@D@F.T)))
                prev=None
                for _ in range(50):
                    F=normal(n,m)
                    F=F/norm(F)
                    p=value(F)
                    assert 0 < p <= Q*(1+1e-10)
                    C=np.linalg.solve(F@D@F.T,F@D)
                    grad=p*(C.conj()-n*F)
                    H=normal(n,m)
                    H-=np.vdot(F,H).real*F
                    H/=norm(H)
                    eps=2e-6
                    numerical=(value(F+eps*H)-value(F-eps*H))/(2*eps)
                    t=theta(p/A,n)
                    u=np.sin(t)**2
                    lim=A**2*(1-u)**(n-2)*(1-n*u)**2
                    current=[abs(numerical-np.vdot(grad,H).real)/max(1,A),
                             max(0,norm(grad)**2-lim)/A**2, 0.,0.]
                    if prev is not None:
                        E,q,s=prev
                        a=acos(min(1., abs(np.vdot(E,F))))
                        gap=abs(asin(q/Q)-asin(p/Q))*Q/A
                        current[2]=max(0.,abs(t-s)-a)
                        current[3]=max(0.,gap-abs(t-s))
                    errors=np.maximum(errors,current)
                    prev=F,p,t
                    count+=1
    print(count,'matrices. Scaled maxima for differential error, profile, distance, angle excess',errors)
    assert count==1200 and errors[0]<2e-5 and max(errors[1:]) < 1e-9


if __name__ == '__main__':
    exact()
    test()
