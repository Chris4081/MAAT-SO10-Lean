"""Falsification checks, independent of all formal proofs. Use Python with NumPy and SciPy."""
from search_cayley import (a, b, basis, energy, inv, normalized, phi, starts, unit, np, minimize, seed)
from itertools import permutations, combinations

# The eigenframe gives four explicit trial planes via triple contraction.
# Their maximum is a lower bound on comass, never treated as the true maximum.
raw, source, sign = [], [], []
for k, blade in enumerate(basis):
    for w in permutations(blade):
        raw.append(tuple(i - 1 for i in w))
        source.append(k)
        sign.append((-1)**sum(i > j for i, j in combinations(w, 2)))
idx = tuple(np.array(raw).T)

def shadow(x):
    Y = np.zeros((10,)*4)
    Y[idx] = x[source]*sign
    flat = Y.reshape(10, -1)
    lam, V = np.linalg.eigh((flat @ flat.T)/6)
    E = V[:, -1:-5:-1]
    sub = np.einsum("abcd,ai,bj,ck->ijkd", Y, E, E, E, optimize=True)
    U = np.array([sub[triple] for triple in combinations(range(4), 3)])
    r2 = np.max(np.sum(U*U,axis=1))
    n,p,*_ = inv(x)
    return (4*p-5*n*(2*n-4*r2))/n**2, (lam[:-4].sum()-2*n+4*r2)/n

def fixed(x,K):
    n,p,c,dp,dc = inv(x)
    return 3*(n-1)**2+a*p+b*c+K*c**2, 12*(n-1)*x+a*dp+(b+2*K*c)*dc

def shape(x,k):
    # Test the negative-C sign. The other sign follows by replacing x by -x.
    # This additional target was chosen after the first energy-only search.
    n,p,c,dp,dc = inv(x)
    v,u = p/n**2,c/n**1.5
    return v+k*u*u+1.77*u, (dp/n**2-4*v*x/n+
                                (2*k*u+1.77)*(dc/n**1.5-3*u*x/n))

if __name__ == "__main__":
    print("seed",seed)
    data = [(label, normalized(x)) for label,x in starts()]
    assert len(data)==1440
    margins = np.array([shadow(x) for _,x in data])
    print("sixth / tail: smallest normalized margins for eigenframe lower bound", margins.min(axis=0))
    assert np.isfinite(margins).all() and margins.min()>-1e-9
    x = unit("5678")
    n,p,*_ = inv(x)
    print("nonmaximal projection control, r=0, sixth margin",4*p-10*n*n)
    print("negative control at K=.022", fixed(-.96804425*normalized(phi),.022)[0])
    for f,k in ((fixed,.03),(fixed,.05),(energy,1.65),(shape,.30)):
        test = np.random.default_rng(5150)
        err = []
        for _ in range(12):
            z = normalized(test.standard_normal(210))
            y = normalized(test.standard_normal(210))
            num = (f(z+1e-5*y,k)[0]-f(z-1e-5*y,k)[0])/2e-5
            err.append(abs(num-f(z,k)[1]@y))
        print(f.__name__,k,"max central-difference error",max(err))
        assert max(err)<1e-7
        values, flags, bad = [],0,0
        revisit=[]
        for label,x in data:
            res=minimize(lambda z: f(z,k),x,method="L-BFGS-B",jac=True,
                         options={"ftol":1e-15,"gtol":1e-10,"maxiter":500})
            assert np.isfinite(res.fun) and np.isfinite(res.x).all()
            values.append(res.fun)
            flags+=int(not res.success)
            if not res.success:
                revisit.append(res.x.copy())
            if res.fun < -1e-9:
                bad+=1
                if bad==1:
                    print("candidate", label, res.fun, res.x.tolist())
        print(f.__name__, k, "runs / flags / below -1e-9 / minimum",len(values),flags,bad,min(values))
        # Exploratory follow-up after the primary run. Retain all flags above.
        check=np.random.default_rng(413)
        failures=other=neg=0
        mins=[]
        for y in revisit:
            z=y+0.01*normalized(check.standard_normal(210))
            ans=minimize(lambda x:f(x,k),z,method="BFGS",jac=True,
                         options={"gtol":1e-7,"maxiter":500})
            assert np.isfinite(ans.fun) and np.isfinite(ans.x).all()
            failures+=int(not ans.success)
            other+=int(max(abs(inv(ans.x)[1]),abs(inv(ans.x)[2]))>1e-5)
            neg+=int(ans.fun < -1e-9)
            mins.append(ans.fun)
        print("perturbed flagged endpoints / BFGS flags / nonzero P or C / below -1e-9 / minimum",
              len(mins),failures,other,neg,min(mins,default=None))
    print("No finite search proves a global bound.")
