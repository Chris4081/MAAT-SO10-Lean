"""Exact example for BE = -CF with both products nonzero."""
from exterior import *
Ix=np.array(basis(10,4));deg=np.array([(int(i)&15).bit_count() for i in Ix])
Iy=np.array(basis(10,8));dy=np.array([(int(i)&15).bit_count() for i in Iy])
def measure(X):
    T=rdm(X,10,4)
    h=np.linalg.eigvalsh(T[:4,:4]);l=np.linalg.eigvalsh(T[4:,4:])
    Y=wedge(X,X,10,4,4)
    return np.array([norm(Y),norm(T),8/3-sum(h),norm(Y[dy==3]),h[0]-l[-1],norm(T[:4,4:]),norm(X[deg%2==1])])
S0=56/27
import sympy as sp
terms=['1235','1248','1346','2347','1267','3480','6789','3589']
def idx(st):return tuple((int(i)-1)%10 for i in st)
X=np.array([vector(10,4,[(idx(t),1)]) for t in terms])
M=sp.Matrix([[len(set(x)&set(y)) for x in terms] for y in terms])
assert not any(k==3 for k in M)
t=sp.Symbol('t',real=True)
P=sp.Matrix([t,*([(1-5*t)/3]*3),t,t,t,t])
S=sp.expand((P.T*M*P)[0])
t0=sp.solve(S-sp.Rational(56,27),t)[0]
assert 0.06<t0<0.08 and sum(P).expand()==1
T=[sum(P[i] for i,s in enumerate(terms) if x in s) for x in '1234567890']
assert min(a.subs(t,t0) for a in T[:4])>max(a.subs(t,t0) for a in T[4:])
print('S(t)',S,'t=',t0,float(t0))
print('diag(T)',T)
A=sp.zeros(8)
for i in range(8):
 for j in range(i+1,8):
  if M[i,j]>0:continue
  si=sign(mask(idx(terms[i])),mask(idx(terms[j])))
  print(terms[i],terms[j],si, 'amplitude sign',si*(-1 if j==7 else 1))
  assert P[i]==P[j]==t
  A[i,j]=si
assert A[0,6]==A[4,7]!=0 and A[4,5]!=0 and sum(abs(z) for z in A)==3
V=(np.sqrt(np.array(P.subs(t,t0),float).ravel())*np.array([1]*7+[-1]))@X
q=measure(V)
print('W S delta v^2 order-gap offdiag odd-mass',q)
assert abs(q[0]-float(4*t0**2))<1e-13 and abs(q[1]-S0)<1e-13 and q[3]<1.e-25 and q[4]>.1
