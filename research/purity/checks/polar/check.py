"""Regression tests. Determinant coordinates from the shared exterior.py."""
from exterior import basis,unit,norm,wedge,star,vector
import numpy as np
if not __debug__: raise RuntimeError("Run without -O")
rng=np.random.default_rng(226021)
def mask(n,k):return np.array([(m&15).bit_count()==k for m in basis(10,n)])
I,T,D4=mask(4,1),mask(8,2),mask(4,2)
up=np.triu_indices(4,1)
def draw(shape,cx):return rng.normal(size=shape)+(1j*rng.normal(size=shape) if cx else 0)
for cx in [False,True]:
    for k in range(1000):
        z=rng.uniform(.1,.2); u=rng.uniform(.4,.8-z)
        weights=np.sqrt([u,.8-u,z,.2-z])
        A=np.linalg.qr(draw((4,4),cx))[0]
        J=np.zeros(45,complex)
        J[mask(2,1)]=(A@np.diag(weights)@np.linalg.qr(draw((6,6),cx))[0][:4,:]).ravel()
        F=np.zeros(210,complex)
        mat=draw((4,20),cx)
        if k%10==0:mat[2:]=0
        if k%10==1:
            mat[:]=0
            mat[0,0]=mat[1,-1]=mat[2,1]=mat[3,-2]=1
        F[I]=unit(mat).ravel()
        G=star(wedge(J,F,10,2,4),10,6)[D4].reshape(6,15)
        H=wedge(F,F,10,4,4)[T]
        f=np.linalg.norm(H); D=H/f
        M=np.zeros((4,4),complex);M[up]=D; M=M-M.T
        U,l,V=np.linalg.svd(M)
        s,t=l[0],l[2]
        O=(U*(l>1e-12))@V
        assert np.linalg.norm(O+O.T)<1e-10
        assert abs(np.vdot(O[up],H)-f*(s+t))<1e-10
        assert norm(G)+.35*f*(s+t)<=1.561+1e-10
        r=norm(D.conj()@G)
        assert r<=s*s-(2*s*s-1)*f*s+1e-10
    print('complex' if cx else 'real',k+1,'OK')
