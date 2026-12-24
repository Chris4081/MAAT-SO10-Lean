"""Independent integer tests in the increasing basis, no project or third-party imports."""
from itertools import combinations as choose, permutations, product
from collections import defaultdict
from fractions import Fraction as F
from random import Random

if not __debug__:
    raise SystemExit('enable Python assertions')
axes = range(10)
blades = list(choose(axes,4))
E = blades[0]
def sign(seq):
    return (-1)**sum(a>b for a,b in choose(seq,2))
def entry(x,t):
    return sign(t)*x.get(tuple(sorted(t)),0)
def matrix(x,raw=False):
    pairs = list(product(axes,repeat=2) if raw else choose(axes,2))
    return {(a,b):k for a in pairs for b in pairs if (k:=entry(x,a+b))}
def mul(A,B):
    idx=defaultdict(list)
    for (j,k),b in B.items(): idx[j].append((k,b))
    ab=defaultdict(int)
    for (i,j),a in A.items():
        for k,b in idx[j]: ab[i,k]+=a*b
    return {k:x for k,x in ab.items() if x}
def dot(A,B): return sum(a*B.get(k,0) for k,a in A.items())
def purity(x):
    Q=matrix(x)
    R=matrix(x,True)
    N=dot(x,x)
    q,r=mul(Q,Q),mul(R,R)
    C,T4=dot(q,Q),dot(q,q)
    assert dot(Q,Q)==6*N and dot(R,R)==24*N
    assert (dot(r,R),dot(r,r))==(8*C,16*T4)
    T={(i,j):sum(entry(x,(i,)+u)*entry(x,(j,)+u) for u in choose(axes,3)) for i,j in product(axes,repeat=2)}
    assert sum(T[i,i] for i in axes)==4*N
    D=4*N*N-dot(T,T)
    wedge=defaultdict(int)
    for u,a in x.items():
        for v,b in x.items():
            if len(set(u+v))==8: wedge[tuple(sorted(u+v))]+=a*b*sign(u+v)
    W=dot(wedge,wedge)
    assert 6*N*N-T4==2*D-W and 0<=4*W<=3*D
    return N,C,T4,D,W

pairs=[(2*i,2*i+1) for i in range(5)]
phi={p+q:1 for p,q in choose(pairs[:4],2)}
for u in product(*pairs[:4]):
    k=sum(i%2 for i in u)
    if k%2==0: phi[u]=(-1)**(k//2)
assert len(phi)==14 and purity(phi)[:3]==(14,168,588)

# Page 2 uses the increasing pair basis. On the full 45-dimensional space
# the last term is a projection onto the 28 pairs in the first eight axes.
def cayley_blocks(x):
    pair_basis = list(choose(axes, 2))
    inner = set(choose(range(8), 2))
    Q = matrix(x)
    Q2 = mul(Q, Q)
    assert len(pair_basis) == 45 and len(inner) == 28
    for p, q in product(pair_basis, repeat=2):
        value = Q.get((p, q), 0)
        if p not in inner or q not in inner:
            assert value == 0, (p, q)
        assert Q2.get((p, q), 0) == 2*value + 3*int(p == q and p in inner), (p, q)

    # A row of Q+I on the block fixes the sign vector up to an overall sign.
    # Compare every row of the candidate block against all 45 columns.
    remaining = inner.copy()
    blocks = 0
    while remaining:
        p = min(remaining)
        s = {q: Q.get((p, q), 0) + int(q == p)
             for q in remaining if q == p or Q.get((p, q), 0)}
        assert len(s) == 4 and all(abs(t) == 1 for t in s.values())
        for i, t in s.items():
            for j in pair_basis:
                assert Q.get((i, j), 0) == t*s.get(j, 0) - int(i == j), (i, j)
        remaining.difference_update(s)
        blocks += 1
    assert blocks == 7

cayley_blocks(phi)
print('PASS Cayley Q^2 = 2Q + 3 projection (2,025 entries), zero complement, seven signed blocks')
yang={p+q:1 for p,q in choose(pairs,2)}
assert purity(yang)[-2:]==(240,180)
rng=Random(1701)
for x in [{},{E:1},phi,yang]+[{u:rng.randint(-2,2) for u in blades} for _ in range(5)]:
    z=purity(x)
    # A sign flip on two axes preserves orientation. It reverses e1234.
    flip={u:(-1)**len({0,9}.intersection(u))*a for u,a in x.items()}
    assert purity(flip)==z
print('PASS traces, contraction, wedge, sign reversal, Cayley and 5-pair saturation')
# Exact Hessian from differentiating the independent 45-by-45 trace.
def trans(A): return {(j,i):x for (i,j),x in A.items()}
B=matrix({E:1})
H=[matrix({u:1}) for u in blades]
BH=[mul(B,A) for A in H]
def Tprime(u):
    out={}
    for i,j in product(axes,repeat=2):
        if j in E:
            sub=tuple(x for x in E if x!=j)
            t=entry({u:1},(i,)+sub)*sign((j,)+sub)
            if t:
                out[i,j]=out.get((i,j),0)+t
                out[j,i]=out.get((j,i),0)+t
    return out
tp=[Tprime(x) for x in blades]
D,P,C={},{},{}
assert len(blades) == 210
for i,u in enumerate(blades):
    k=len(set(u)&set(E))
    # On k=2, C'' is six times the Hodge star on the inner pair. With
    # zero-based indices a<b, moving them to the front costs a+b-1 swaps.
    partner = tuple(t for t in E if t not in u) + u[2:] if k == 2 else None
    star = (-1)**(u[0]+u[1]-1) if k == 2 else 0
    for j,v in enumerate(blades):
        I=int(i==j)
        radial=int(i==j==0)
        D[i,j]=16*I+32*radial-2*dot(tp[i],tp[j])-4*k*I
        P[i,j]=24*I+48*radial-8*dot(BH[i],BH[j])-4*dot(trans(BH[i]),BH[j])
        C[i,j]=6*dot(BH[i],H[j])
        assert D[i,j]==[16,12,8,0,0][k]*I
        assert P[i,j]==[24,24,16,0,0][k]*I
        assert C[i,j] == (6*star if v == partner else 0), (u, v, C[i,j])
assert sum(value != 0 for value in C.values()) == 90
assert C==trans(C)
C2=mul(C,C)
assert C2=={(i,i):36 for i,u in enumerate(blades) if len(set(E)&set(u))==2}
assert sum(C[i,i] for i in range(210))==0
sectors = [sum(len(set(u) & set(E)) == k for u in blades) for k in range(5)]
assert sectors == [15, 80, 90, 24, 1]
# Symmetry, trace zero and the square 36I split the middle 90 equally.
print('PASS 44,100 entries per Hessian of D, P, C at e1234, including all 90 nonzero Hodge signs')
print('PASS sector dimensions 15,80,45,45,24,1')
def probe(direction):
    amps={blades.index(k):v for k,v in direction.items()}
    def eval2(A):
        return F(sum(a*b*A.get((i,j),0) for i,a in amps.items() for j,b in amps.items()),dot(amps,amps))
    return [eval2(D),eval2(P),eval2(C2)/18,eval2(C)]
M=[probe({(4,5,6,7):1}),probe({(0,4,5,6):1})]+[probe({(0,1,4,5):1,(2,3,4,5):s}) for s in [1,-1]]
assert M==[[16,24,0,0],[12,24,0,0],[8,16,2,6],[8,16,2,-6]]
def term(s):
    v=sign(s)
    for i,j in enumerate(s): v*=M[i][j]
    return v
assert sum(term(s) for s in permutations(range(4)))==-2304
print('PASS det = -2304. Changing b to -b interchanges k=2 sectors.')
a,b=F('0.08355109347883612'),F('0.14786264428575807')
r=(1+3*b/(8*a))/2
xi=(1-r*r)/2
d2=(8*a-3*b)**2/(24**2*6*(4*a+b/r)**2)
m=min(3*xi**2,a*(1-xi)*min(xi,d2))
assert F('1385.8860') < b*b/(4*m) < F('1385.8862')
# Check the rounded point threshold using rational square-root comparisons.
for endpoint in (F('0.02173521'),F('0.021735211')):
    assert ((3*a+F(72,7)*endpoint)**2*14 < (12*b)**2)==(endpoint==F('0.02173521'))
def ray(t,K):
    return 3*(14*t*t-1)**2+588*a*t**4-168*b*t**3+K*168**2*t**6
t=F(258,1000)
assert ray(t,F(22,1000))<0
print('PASS sufficient coefficient',float(b*b/(4*m)),'and negative ray at K=.022, t=.258:',float(ray(t,F(22,1000))))
