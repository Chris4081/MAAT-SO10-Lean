"""Independent exact check using only the two flattenings, not the wedge Hessian.
Requires SymPy. Cloud comparison in the final, optional step."""
from itertools import combinations as choose
from collections import Counter
import sympy as sp
from pathlib import Path
import runpy, contextlib, io
if not __debug__: raise RuntimeError("Run without -O")
n=10
inds=list(choose(range(n),4)); loc={a:i for i,a in enumerate(inds)}
m=len(inds)
v=sp.zeros(m,1)
for a,b in choose(range(5),2): v[loc[2*a,2*a+1,2*b,2*b+1]]=1
v[0]=3
par=[sum(i<4 for i in t)%2 for t in inds]
def sg(a): return (-1)**sum(i>j for i,j in choose(a,2))
def flattening(k):
    row={a:i for i,a in enumerate(choose(range(n),k))}
    col={a:i for i,a in enumerate(choose(range(n),4-k))}
    R,S=len(row),len(col)
    cells=[]
    X=sp.MutableSparseMatrix.zeros(R,S)
    for t,b in enumerate(inds):
        cells.append([])
        for first in choose(b,k):
            rest=tuple(i for i in b if i not in first)
            a,c,s=row[first],col[rest],sg(first+rest)
            cells[-1].append((a,c,s))
            X[a,c]=s*v[t]
    P=X*X.T
    U=sp.MutableSparseMatrix.zeros(m,R*R)
    V=sp.MutableSparseMatrix.zeros(m,R*R)
    D=sp.MutableSparseMatrix.zeros(m,m)
    # First variation of M M*, divided by i for imaginary h.
    # D is the Gram matrix tr(P H H*), not necessarily diagonal.
    for t,L in enumerate(cells):
        for a,c,s in L:
            for j in range(R):
                z=s*X[j,c]
                if z:
                    U[t,a*R+j]+=z;U[t,j*R+a]+=z
                    V[t,a*R+j]+=z;V[t,j*R+a]-=z
    cols=[[] for _ in range(S)]
    for t,L in enumerate(cells):
        for a,c,s in L:cols[c].append((t,a,s))
    for L in cols:
        for i,a,s in L:
            for j,b,t in L:
                if P[a,b]:D[i,j]+=s*t*P[a,b]
    return U*U.T+2*D,V*V.T+2*D,D
# F = 9 tr((Q Q*)^2) - 9 tr(T^2) - 11 N^2.
A,B,G=flattening(1); C,D,J=flattening(2)
N=v.dot(v)
assert (G*v).dot(v)==672 and (J*v).dot(v)==1068
assert (9*J-9*G)*v==11*N*v
constraints=sp.Matrix.hstack(v,G*v)
assert constraints.rank()==2
P=sp.eye(m)-constraints*(constraints.T*constraints).inv()*constraints.T
assert P==P.T and P*P==P and P*constraints==sp.zeros(m,2)
def generator(a,b):
    # e_b is replaced by e_a.
    z=sp.zeros(m,1)
    for j,t in enumerate(inds):
        if not v[j] or b not in t or (a in t and a!=b):continue
        r=tuple(a if i==b else i for i in t)
        z[loc[tuple(sorted(r))]]+=sg(r)*v[j]
    return z
real=sp.Matrix.hstack(*(generator(a,b)-generator(b,a) for a,b in choose(range(10),2)))
imag=sp.Matrix.hstack(*(generator(a,b)+generator(b,a) for a,b in choose(range(10),2)),
                      *(generator(i,i) for i in range(10)))
def inspect(H,proj,orbit,normals):
    assert H==H.T and proj*orbit==orbit and H*orbit==sp.zeros(m,orbit.cols)
    S=proj*H*proj
    edges={j:set() for j in range(m)}
    for i,j in S.todok():
        assert par[i]==par[j]
        edges[i].add(j)
    for odd in [0,1]:
        subset=[i for i in range(m) if par[i]==odd]
        rem=set(subset); allroots=Counter()
        while rem:
            u=rem.pop(); block={u}; todo=[u]
            while todo:
                for j in edges[todo.pop()]:
                    if j in rem: rem.remove(j);block.add(j);todo.append(j)
            ix=sorted(block)
            Q=S.extract(ix,ix)
            roots=Q.eigenvals()
            assert sum(roots.values())==len(ix) and all(t<=0 for t in roots)
            allroots.update(roots)
        if not odd:allroots[0]-=normals
        dim=len(subset)-(0 if odd else normals)
        r=orbit[subset,:].rank()
        assert r==allroots[0] and sum(allroots.values())==dim
        print('odd' if odd else 'even','dim',dim,'negative',dim-r,'orbit',r,'spectrum',sorted(allroots.items()))
Hreal=9*C-9*A-11*(2*N*sp.eye(m)+4*v*v.T)
Himag=9*D-9*B-11*2*N*sp.eye(m)
print("Real variations");inspect(Hreal,P,real,2)
print("Imaginary variations");inspect(Himag,sp.eye(m),imag,0)
cloud=Path(__file__).resolve().parents[1]/'Cloud/hess89.py'
if cloud.is_file():
    with contextlib.redirect_stdout(io.StringIO()):
        ref=runpy.run_path(str(cloud))
    for Q,F in zip((Hreal,Himag),ref['fulls']):
        assert Q==sp.Matrix(F.tolist())
    print('All 88200 entries agree before projection.')
