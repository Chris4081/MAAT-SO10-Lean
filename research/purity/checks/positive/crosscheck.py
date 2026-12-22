# Adapted from the Cloud cross-check for the second cover. See the repository MIT license.
"""Reconstruction from §8. Decimal seeds from cover, fresh odd tangencies. Python 3."""
from fractions import Fraction as F
from math import isqrt, sqrt
from pathlib import Path
if not __debug__: raise RuntimeError("Run without -O")
def root(x,upper=False):
    base=10**16
    i=isqrt((base**2*x.numerator)//x.denominator)
    assert F(i,base)**2<=x<F(i+1,base)**2
    return F(i+int(upper),base)
def dual(C,rho,A,coords):
    val=C*A+rho*rho/(4*C)
    # optimize the affine majorant on each rectangle separately
    for p,b,cap,seed in coords:
        t=min(cap,b/(2*C*p)) if seed is None else seed
        val+=C*p*t*t+max(0,b-2*C*p*t)*cap
    return val
def odd(r,l,rho,u):
    # independent float search in the Young parameter and dual multiplier
    r,l,w,u=map(float,(r,l,rho,u))
    d=1-r
    def trial(p):
        G=1.5+1.25/p;A=.75-r*d+(5/6+p)*r*r+G*d*d
        # x saturated or free, f free
        C=.5*sqrt((w*w+u*u/2+l*l/G)/A)
        x=min(sqrt(r*d),u/(4*C))
        if x==sqrt(r*d): C=.5*sqrt((w*w+l*l/G)/(A-2*r*d))
        f=min(d,l/(2*G*C))
        return C*(A-2*x*x-G*f*f)+w*w/(4*C)+u*x+l*f,C
    from math import exp
    a,b=-28.,12.
    for _ in range(90):
        x=(2*a+b)/3;y=(2*b+a)/3
        if trial(exp(x))[0]<trial(exp(y))[0]:b=y
        else:a=x
    p=exp((a+b)/2)
    return F(str(p)),F(str(trial(p)[1]))
def verify(n):
    rows=iter(Path(__file__).with_name('cover.txt').read_text().splitlines())
    stack=[[(F(0),F(33,50)),(F(0),F(1,3)),(F(1,50),F(23,75))]]
    count=leaves=0;ev=od=F(100)
    while stack:
        box=stack.pop();tag=next(rows).split()
        if len(tag)==1:
            i=['L','Z','D'].index(tag[0]);a,b=box[i];c=(a+b)/2
            for interval in [(c,b),(a,c)]:
                new=box.copy();new[i]=interval;stack.append(new)
            continue
        assert tag[0]=='Y' and len(tag)==2
        leaves+=1
        ang,(z,Z),ds=box;l=sum(ang)/2
        K=min(root(F(31,27)*(1+l*t)**2/(1+t*t)) for t in ang)
        assert K*K>=F(31,27)*l*l
        # square after rounding the two roots up
        k=(root(Z,True)+root(4-3*Z,True))/2
        u=root(4*(1-z),True)
        spans=[]
        for _ in range(int(tag[1])):
            rho,sigma,mode,j,*params,a,b=map(F,next(rows).split())
            assert mode==0 and rho>0 and j>0 and len(params)==8 and 0<=a<b<=1
            count+=1;spans.append((a,b))
            A=min(K+rho*root(t*(F(8,9)-F(5,12)*t))-sigma*(F(4,3)+t) for t in ds)
            assert A>0
            for s,(eta,C,x,y) in zip((a,b),(params[:4],params[4:])):
                assert 0<eta<1 and C>0
                U=(2*s-1)**2/eta;B=4*(1-s)**2/(1-eta)
                val=dual(C,rho,s*s+F(4,3)*U+B,[(s*s/k**2+U,s,k,x),(B,l*(s*j+(1-s)/j),F(1),y)])
                ev=min(ev,A+(4-2*s)*sigma-(1-s)/A-val)
            for i in range(n):
                mid=F(2*i+1,2*n)
                p,C=odd(mid,l,rho,u);assert p>0 and C>0
                G=F(3,2)+F(5,4)/p
                for r in (F(i,n),F(i+1,n)):
                    d=1-r;cap=(mid*d+(1-mid)*r)/root(4*mid*(1-mid))
                    # for convex interpolation use SAME x0,y0 at both endpoints
                    xx=min(root(mid*(1-mid),True),u/(4*C))
                    yy=min(1-mid,l/(2*G*C))
                    val=dual(C,rho,F(3,4)-r*d+(F(5,6)+p)*r*r+G*d*d,[(2,u,cap,xx),(G,l,d,yy)])
                    od=min(od,A+(3-2*r)*sigma-val)
        cur=0
        for a,b in sorted(spans):assert a==cur;cur=b
        assert cur==1
    assert next(rows,None) is None and (leaves,count)==(71,491)
    print(leaves,count,2*count,2*n*count,'lower margins (units 1e-10)',int(ev*10**10//1),int(od*10**10//1),flush=True)
    return ev,od
if __name__=='__main__':
    e,o=verify(32)
    assert min(e,o)>F(2,1000)
