from exterior import *
from fractions import Fraction as R
a,c,d,e,g,f,ce,Z=map(R,('.3125','.25','.14','.0875','1.22','.0989','.10555','.45'))
s=ce**2/(c*e)
k=R(3,2)-f**2/(8*d*d)
p=R(1,4)
bound=((1-p)*k+2*p)*(1-p*s/(1+p))
print('s, g², g² needed by Z, cap1, cap joint',*[float(t) for t in (s,g*g,Z**2/(4*c*d),k,bound)])
print('exact Z² margin',Z**2-4*c*d*k)
assert bound<k<Z**2/(4*c*d)<g*g
rng=np.random.default_rng(15289)
deg=lambda i:(i&15).bit_count()
Fids=np.array([deg(i)==1 for i in basis(10,4)])
ci=np.array([deg(i)==2 for i in basis(10,4)])
rows=np.array([deg(i)==3 for i in basis(10,8)])
i,j,h,sg=incidence(10,4,8)
J=unit(vector(10,2,[((k,k+4),1) for k in range(4)]))
ref=wedge(J,vector(10,2,[((8,9),1)]),10,2,2)
def test(F,E):
    F=unit(F)
    f2=norm(wedge(F,F,10,4,4))
    A=np.zeros((45,210),complex)
    np.add.at(A,(h,i),sg*F[j])
    U=A[rows][:,ci]
    P=np.kron(np.eye(6),star(E,6,4)[:,None])
    Q=U.conj().T@U
    k=1.5-f2/8
    assert np.linalg.eigvalsh(Q)[-1]<=k+1e-10
    # non-linear interpolation follows from weighted Cauchy. Test g²+tau s for all C via envelope
    for p in [.25,.5,1.]:
        D=(1-p)*k+2*p
        assert np.linalg.eigvalsh(Q+(D*p/(1+p))*P@P.conj().T)[-1]<=D+1e-10
for cx in (False,True):
    for n in range(200):
        F=vec(10,4,rng,cx)*Fids
        if n%2:F=ref+10**rng.uniform(-5,-.4)*F
        test(F,vec(6,4,rng,cx))
test(ref,vec(6,4,rng))
print('401 full C-operator tests passed for p=0,1/4,1/2,1')
