from itertools import combinations as comb
import numpy as np
from sympy import Matrix
from scipy.sparse.csgraph import connected_components
from scipy.sparse import csr_matrix
def sg(a,b):return (-1)**sum(i>j for i in a for j in b)
I=list(comb(range(10),4));J=list(comb(range(10),3));L=list(comb(range(10),8))
P=[i for i,t in enumerate(I) if t[0]%2==0 and t[1]==t[0]+1 and t[2]%2==0 and t[3]==t[2]+1]
v=np.zeros(210,int);v[P]=1;v[0]=3
C=np.zeros((10,len(J)),int)
for k in P:
 for j,i in enumerate(I[k]): C[i,J.index(tuple(t for t in I[k] if t!=i))]=(-1)**j*v[k]
T=C@C.T
A=np.zeros((210,10,10),int)
for k,t in enumerate(I):
 for j,i in enumerate(t):A[k,i]=(-1)**j*C[:,J.index(tuple(r for r in t if r!=i))]
Z=np.zeros((45,210),int)
for i,t in enumerate(I):
 for k in P:
  if not set(t)&set(I[k]):Z[L.index(tuple(sorted(t+I[k]))),i]+=sg(t,I[k])*v[k]
Y=Z@v
B=np.zeros((210,210),int)
for i,t in enumerate(I):
 for k,r in enumerate(I):
  if not set(t)&set(r):B[i,k]=sg(t,r)*Y[L.index(tuple(sorted(t+r)))]
D=np.diag([sum(T[j,j] for j in t) for t in I])
print('N, purity raw, W raw',v@v,(T*T).sum(),Y@Y)
assert np.all(9*(Z.T@Y+D@v)==29*(v@v)*v)
fulls=[]
for s in (1,-1):
 R=(A+s*A.transpose(0,2,1)).reshape(210,-1)
 F=9*(4*Z.T@Z+2*s*B+R@R.T+2*D)-29*(36*np.eye(210,dtype=int)+(2+2*s)*np.outer(v,v))
 U=np.eye(210,dtype=int)
 if s==1:
  u=Matrix([v.tolist(),(D@v).tolist()]).nullspace()
  V=Matrix.hstack(*[x*6 for x in u])
  assert all(t.is_Integer for t in V) and len(u)==208
  U=np.array(V,int)
  assert not (v@U).any() and not (v@D@U).any()
 full=F.copy()
 fulls.append(full)
 F=U.T@F@U
 n,ids=connected_components(csr_matrix(F))
 print(s,'dims',F.shape,'blocks',n,'largest',max(np.bincount(ids)))
 from collections import Counter
 polys=Counter(); null=0
 for i in range(n):
  x=np.where(ids==i)[0]
  coeff=Matrix(F[np.ix_(x,x)]).charpoly().all_coeffs()
  assert all(q>=0 for q in coeff)
  null+=len(coeff)-1-max(j for j,q in enumerate(coeff) if q)
  polys[tuple(coeff)]+=1
 # R encodes the adjoint of the infinitesimal orbital action with opposite sign sector
 orbit=(A-s*A.transpose(0,2,1)).reshape(210,-1)
 rank=Matrix(orbit).rank()
 assert rank==null
 if s==1: assert not (v@orbit).any() and not (v@D@orbit).any()
 assert not (full@orbit).any()
 print('nullity',null,'orbit rank',rank,'negative',len(F)-null)
 for coeff,k in polys.items():print(k,coeff)# Direct exact Gaussian-integer recomputation from complex coefficient pairs.
pairs=[(j,k,L.index(tuple(sorted(a+b))),sg(a,b)) for j,a in enumerate(I) for k,b in enumerate(I) if set(a).isdisjoint(b)]
def val(x,y):
 C=np.zeros((2,10,120),int)
 for j,t in enumerate(I):
  for i,h in enumerate(t):
   C[:,h,J.index(t[:i]+t[i+1:])]=(-1)**i*np.array([x[j],y[j]])
 U=C[0]@C[0].T+C[1]@C[1].T
 V=C[1]@C[0].T-C[0]@C[1].T
 R=np.zeros(45,int);S=np.zeros(45,int)
 for j,k,h,t in pairs:
  R[h]+=t*(x[j]*x[k]-y[j]*y[k])
  S[h]+=t*(x[j]*y[k]+y[j]*x[k])
 return 9*int(R@R+S@S+(U**2+V**2).sum())-29*int(x@x+y@y)**2
rng=np.random.default_rng(897)
zero=np.zeros(210,int)
assert val(v,zero)==0
for _ in range(40):
 x,y=rng.integers(-2,3,(2,210))
 coeff=x@fulls[0]@x+y@fulls[1]@y
 assert val(v+x,y)+val(v-x,-y)-2*val(x,y)==2*coeff
print('40 exact directional replays passed')
