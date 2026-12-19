"""Direct complex coordinates, adversarial ascent and sharpness controls.

Run with Python 3 and NumPy. The two norms and both flattenings use
increasing index sets. No real-to-complex substitution of Q^2 is made.
"""
from itertools import combinations as choose
import numpy as np

if not __debug__:
    raise RuntimeError("Run without -O")
rng=np.random.default_rng(128521)
basis=list(choose(range(10),4))
idx={k:i for i,k in enumerate(basis)}
def sign(i,j):
    return (-1)**sum(a>b for a in i for b in j)
def flatten(k):
    rows=list(choose(range(10),k))
    cols=list(choose(range(10),4-k))
    data=[(a,b,idx[tuple(sorted(i+j))],sign(i,j))
          for a,i in enumerate(rows) for b,j in enumerate(cols)
          if set(i).isdisjoint(j)]
    r,c,f,s=np.array(data).T
    def matrix(x):
        M=np.zeros((len(rows),len(cols)),complex)
        M[r,c]=s*x[f]
        return M
    def reverse(M):
        z=np.zeros(210,complex)
        np.add.at(z,f,s*M[r,c])
        return z
    return matrix,reverse
single,back=flatten(1)
pairs,_=flatten(2)
eight={s:i for i,s in enumerate(choose(range(10),8))}
o,i,j,s=np.array([(eight[tuple(sorted(a+b))],p,q,sign(a,b))
                  for p,a in enumerate(basis) for q,b in enumerate(basis)
                  if set(a).isdisjoint(b)]).T
def norm(x):
    return np.vdot(x,x).real
def unit(x):
    return x/np.sqrt(norm(x))
def data(x,check=False):
    y=np.zeros(45,complex)
    np.add.at(y,o,s*x[i]*x[j])
    U=single(x)
    T=U@U.conj().T
    N=norm(x)
    D=4*N*N-norm(T)
    W=norm(y)
    if check:
        V=pairs(x)
        F=V@V.conj().T
        assert abs(T.trace()-4*N)<1e-10 and abs(F.trace()-6*N)<1e-10
        assert abs(W-(2*N*N-2*norm(T)+norm(F)))<1e-10
        assert abs((3*D-4*W)-4*(N*N+20*norm(T/4)-36*norm(F/6)))<1e-10
        assert 4*W<=3*D+1e-10
    # Euclidean gradient of W - 3D/4 divided by four
    g=np.zeros(210,complex)
    np.add.at(g,i,s*y[o]*np.conj(x[j]))
    g+=.75*back(T@U)-3*N*x
    return D,W,g
def sample():
    return unit(rng.normal(size=210)+1j*rng.normal(size=210))
def pairing(k):
    q=np.zeros(210,complex)
    for a,b in choose(range(k),2):
        q[idx[(2*a,2*a+1,2*b,2*b+1)]]=1
    return unit(q)
def main():
    x=pairing(5)
    y=sample()
    v=sample()
    eps=1e-6
    D,W,g=data(y,True)
    loss=lambda z: data(z)[1]-.75*data(z)[0]
    assert abs((loss(y+eps*v)-loss(y-eps*v))/(2*eps)-4*np.vdot(g,v).real)<1e-7
    F=pairs(x)@pairs(x).conj().T
    assert np.allclose(np.linalg.eigvalsh(F/6),[1/60]*44+[4/15])
    assert abs(norm(F/6)-1/12)<1e-12
    for z,ratio in ((pairing(4),.5),(x,.75)):
        D,W,_=data(z,True)
        assert abs(W/D-ratio)<1e-12
    e=np.eye(210,dtype=complex)[0]
    assert data(e,True)[:2]==(0,0)
    # Naive complex square changes with global phase, the trace-one RDM does not.
    M=pairs(x*np.exp(1j*np.pi/4))
    assert abs(np.trace(M@M/6)-1j)<1e-12
    assert np.allclose(M@M.conj().T,F)
    # Axis phases preserve equality, independent blade phases need not.
    phases=np.exp(2j*np.pi*rng.random(10))
    z=x*np.prod(phases[np.array(basis)],axis=1)
    D,W,_=data(z,True)
    assert abs(W-.75*D)<1e-12
    print("Slater, four and five pairs, spectrum, phase and gradient controls passed")
    print("Incorrect unstarred square has trace i in the global phase control")
    for mode in ('dense','blade phases','near Yang','near Slater'):
        top=0
        best=-1e9
        for k in range(24):
            z=sample()
            if mode=='blade phases':
                z=x*np.exp(2j*np.pi*rng.random(210))
            if mode=='near Yang':
                z=unit(x+10**(-1-k%4)*z)
            if mode=='near Slater':
                z=unit(e+10**(-1-k%4)*z)
            for step in range(51):
                D,W,g=data(z,True)
                best=max(best,W-.75*D)
                if D>1e-7:
                    top=max(top,W/D)
                z=unit(z+.3*(g-z*np.vdot(z,g)))
        print(mode, "1224 evaluations, max W/D (D>1e-7)",round(top,10),
              "max signed excess",format(best,'.3g'))
    print("Numerical search only, 0 violations above 1e-10")
if __name__=="__main__":
    main()
