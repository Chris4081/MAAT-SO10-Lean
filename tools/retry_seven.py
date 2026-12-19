"""Reconstruct the initial conditions for flagged or nonzero CSV rows.

Pass the original shape.csv as an argument. This is a new post-hoc search
with the project's own contractions. The CSV contains no final coordinates.
"""
from itertools import combinations, product
from pathlib import Path
import sys
from search_sixth import np, basis, normalized, inv, shape, minimize


def seed_form():
    # The supplied shape.py uses an alternative coordinate sign convention.
    x = np.zeros(210)
    for i, j in combinations(range(4), 2):
        x[basis.index((2*i+1, 2*i+2, 2*j+1, 2*j+2))] = -1
    for bits in product(range(2), repeat=4):
        t = tuple(2*i+1+bit for i,bit in enumerate(bits))
        x[basis.index(t)] = -(1j**sum(bits)).real
    return x


def initial(i, cayley):
    rng = np.random.default_rng(148000+i)
    x = normalized(rng.normal(size=210))
    if i % 4 == 0:
        x += cayley*rng.uniform(.01, 2)
    if i % 4 == 1:
        x[0] += rng.uniform(1, 20)
    if i % 4 == 2:
        x[rng.choice(210,205,replace=False)] *= .0001
    return x


if __name__ == "__main__":
    data = np.loadtxt(Path(sys.argv[1]), delimiter=",")
    assert data.shape == (2048,5) and np.isfinite(data).all()
    assert np.array_equal(data[:,0],np.arange(len(data)))
    cayley = seed_form()
    print("seed form N,P,C", *inv(cayley)[:3])
    for label, chosen in [
        ("original flags",data[:,4]==0),
        ("nonzero signed objective",np.abs(data[:,1])>1e-7),
    ]:
        scores, failed, restarts = [], [], []
        for i in np.flatnonzero(chosen):
            x = initial(int(i), cayley)
            result = minimize(lambda y: shape(y,.30),x,method="BFGS",jac=True,
                              options={"gtol":1e-7,"maxiter":500})
            assert np.isfinite(result.fun) and np.isfinite(result.x).all()
            if not result.success:
                failed.append(int(i))
                restarts.append((int(i),normalized(result.x)))
            n,p,c,*_ = inv(normalized(result.x))
            assert abs(n-1) < 1e-10
            scores.append(p+.30*c*c-1.77*abs(c))
        print(label,"runs",len(scores),"BFGS flags",failed)
        print("min, max, below -1e-9",min(scores),max(scores),sum(v < -1e-9 for v in scores))
        # Follow-up on normalized endpoints after the BFGS precision warnings.
        if restarts:
            retry_scores, retry_failed = [], []
            for i,z in restarts:
                ans = minimize(lambda y: shape(y,.30),z,method="L-BFGS-B",jac=True,
                               options={"gtol":1e-7,"ftol":1e-15,"maxiter":500})
                assert np.isfinite(ans.fun) and np.isfinite(ans.x).all()
                if not ans.success:
                    retry_failed.append(i)
                _,p,c,*_ = inv(normalized(ans.x))
                retry_scores.append(p+.30*c*c-1.77*abs(c))
            print("normalized follow-up runs",len(restarts),"L-BFGS-B flags",retry_failed)
            print("min, max, below -1e-9",min(retry_scores),max(retry_scores),
                  sum(v < -1e-9 for v in retry_scores))
