"""Exploratory inverse fit and unconstrained energy search in 210 coordinates.

Use NumPy and SciPy. A nonzero residual is never an infeasibility proof.
All fitting choices were made after finding the scalar witnesses.
"""
from search_sixth import fixed, normalized
from search_cayley import np, basis, minimize, inv, phi, e
from itertools import combinations as choose

seed=600313
rng=np.random.default_rng(seed)
tags=np.array([sum(j<=4 for j in word) for word in basis])
index={x:k for k,x in enumerate(basis)}
tri=list(choose(range(1,11),3))
rows,cols,signs=[],[],[]
for word in basis:
    for j,i in enumerate(word):
        rows.append(i-1)
        cols.append(tri.index(word[:j]+word[j+1:]))
        signs.append((-1)**j)
signs=np.array(signs).reshape(210,4)


def star(x):
    y=np.zeros_like(x)
    for k in np.flatnonzero(tags==2):
        i,j,h,l=basis[k]
        other=tuple(sorted({1,2,3,4}-{i,j}))
        y[index[other+(h,l)]]=x[k]*(-1)**(i+j-3)
    return y


def components(y):
    d=y*(tags==2)
    dual=star(d)
    return [y*(tags==0),y*(tags==1),(d+dual)/2,(d-dual)/2]


def target(r,z,s0,s1,p,c,t,omega):
    s2=1-r*r-s0-s1
    radii=np.sqrt([s0,s1,(s2-z)/2,(s2+z)/2]) # C<0, unoriented projection -z
    def field(y):
        return r*e+sum(a*normalized(v) for a,v in zip(radii,components(y)))
    def fit(y):
        x=field(y)
        n,P,C,dP,dC=inv(x)
        Y=np.zeros((10,120))
        Y[rows,cols]=(x[:,None]*signs).ravel()
        lam,U=np.linalg.eigh(Y@Y.T)
        err=lam-np.array(t[::-1])
        grad=((4*((U*err)@U.T@Y))[rows,cols].reshape(210,4)*signs).sum(1)
        # W_Z follows from D, P_Z and the sectors by the scale identity.
        Z=x-r*e
        _,PZ,_,dPZ,_=inv(Z)
        D=4*n*n-lam@lam
        WZ=2*(D-r*r*(8*s0+6*s1+4*s2))-PZ
        dD=16*n*x-((4*(Y@Y.T@Y))[rows,cols].reshape(210,4)*signs).sum(1)
        loss=err@err+(P-p)**2+(C-c)**2+(WZ-omega)**2
        g=grad+2*((P-p)*dP+(C-c)*dC+(WZ-omega)*(2*dD-dPZ))
        return loss,sum(a*(u-v*((v@u)/(v@v)))/np.linalg.norm(v)
                        for a,v,u in zip(radii,components(y),components(g)))
    return field,fit


if __name__=='__main__':
    print("seed",seed,"post-hoc targets, all free runs use 210 coordinates")
    for K in (.022,.03,.0355):
        simple=fixed(e,K)[0]
        cay=minimize(lambda x:fixed(x,K),-.256*phi,jac=True,method='L-BFGS-B',
                     options={'ftol':1e-14,'gtol':1e-9,'maxiter':500})
        print("control",K,"simple",round(simple,9),"Cayley start",round(cay.fun,9),cay.success)
        assert abs(simple)<1e-9 and (cay.fun < -1e-8)==(K==.022)
    trials=[(.555,.57,.11,.005,2.268884,-2.4,[.722]*4+[.33,.33,.276,.086,.045,.045],.37),
            (.543,.56,.032,.004,2.262304,-2.38,[.858,.858]+[.504]*4+[.142,.042,.042,.042],.434)]
    for args in trials:
        field,fit=target(*args)
        fits=[]
        flags=0
        retry=[]
        free={k:[] for k in (.03,.0355)}
        for i in range(24):
            y=rng.standard_normal(210)
            if i<3:
                v=normalized(rng.standard_normal(210))
                h=1e-5
                dx=(fit(y+h*v)[0]-fit(y-h*v)[0])/(2*h)
                assert abs(dx-fit(y)[1]@v)<1e-7
            res=minimize(fit,y,method='L-BFGS-B',jac=True,
                         options={'ftol':1e-13,'gtol':1e-8,'maxiter':350})
            flags+=int(not res.success)
            fits.append(res.fun)
            if not res.success:  # follow up all original flags, keep original endpoints for free runs
                retry.append(minimize(fit,res.x,method='L-BFGS-B',jac=True,
                                      options={'ftol':1e-13,'gtol':1e-8,'maxiter':1400}))
            for k in free:
                out=minimize(lambda x:fixed(x,k),.975*field(res.x),method='L-BFGS-B',jac=True,
                             options={'ftol':1e-14,'gtol':1e-8,'maxiter':600})
                assert np.isfinite(out.fun)
                free[k].append((out.fun,out.success))
                if out.fun < -1e-9:
                    print("recheck",k,out.fun,out.x.tolist())
        print("r",args[0],"fits / solver flags / min squared residual",len(fits),flags,round(min(fits),9))
        print("follow-up fits / remaining flags / best residual including retries",
              len(retry),sum(not v.success for v in retry),round(min(fits+[v.fun for v in retry]),9))
        for k,runs in free.items():
            print("K",k,"runs / flags / below -1e-9 / minimum rounded",len(runs),
                  sum(not ok for v,ok in runs),sum(v< -1e-9 for v,ok in runs),round(min(v for v,ok in runs),9))
    print("Finite search only. The inverse fits do not impose global nearestness.")
