from exterior import *
from math import sqrt
if not __debug__: raise RuntimeError('Enable assertions')
rng=np.random.default_rng(550915)
I=np.array([(m&15).bit_count()==1 for m in basis(10,4)])
sec=np.array([(m&768).bit_count() for m in basis(10,4)])
def value(J,F):
    return norm(wedge(J,F,10,2,4))+.35*sqrt(norm(wedge(F,F,10,4,4)))
for cx in [False,True]:
    best=0
    for i in range(500):
        t=rng.uniform(.1,.2);l=rng.uniform(.4,.8-t)
        if i%10==0:l,t=.4,.1
        L=np.sqrt([l,.8-l,t,.2-t])
        J=vector(10,2,[((k,k+4),z) for k,z in enumerate(L)])
        F=unit(vec(10,4,rng,cx)*I)
        for mask0 in [I,sec==1,sec!=1]:
            x=unit(F*mask0)
            best=max(best,value(J,x))
        M=F[I].reshape(4,20);trip=list(combinations(range(6),3))
        Y=M[:,[trip.index((j,4,5)) for j in range(4)]]
        G=np.diag((1-L[:,None]**2-L**2).ravel())+np.outer(np.diag(L).ravel(),np.diag(L).ravel())
        assert abs(norm(wedge(J,F*(sec==2),10,2,4))-np.vdot(Y.ravel(),G@Y.ravel()))<1e-10
        # exact numerical eigenvalue for each sampled test direction, all X,Y
        S=np.zeros((16,16))
        for k,j in combinations(range(4),2):
            a=np.zeros((4,4));a[k,j]=L[j];a[j,k]=-L[k]
            S+=np.outer(a.ravel(),a.ravel())
        D=rng.normal(size=(4,4))+1j*cx*rng.normal(size=(4,4))
        if i%10==0:D=np.eye(4,k=1)[:,:]*np.array([0,1,0,0])
        D=unit(D-D.T)*sqrt(2)
        A=.35*np.kron(D,np.eye(4))
        best=max(best,np.linalg.eigvalsh(np.block([[S,A],[A.conj().T,G]]))[-1])
    assert best<1.50015
    print('complex' if cx else 'real',500,'tests, largest objective or eigenvalue',best)
