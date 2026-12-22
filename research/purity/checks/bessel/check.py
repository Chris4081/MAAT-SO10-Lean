from fractions import Fraction as Q
from math import isqrt
if not __debug__: raise RuntimeError("Enable assertions")
def up(x):
    assert x>=0
    return Q(isqrt(int(x*10**20))+1,10**10)
a,b,c,d,e,U,h,y,m=map(Q,'.309 .212 .254 .14 .085 .0796 .19 .32 .886'.split())
ell,p=Q('.3'),Q('.23')
R=e-U
# F1: high block A, next B.  A+B <= 16/7, A<=4/3.
D=Q(8,7)+up(Q(4,21)**2+ell**2)
def cell(lo,hi):
    K=1+up(lo*(1-lo))
    M=max(min(D,K+ell),(hi+K+up((hi-K)**2+4*ell**2))/2)
    assert (M-hi)*(M-K)>=ell**2 and M>=max(hi,K)
    # product (A-Bf)(1-C(y-f)^2) bounded by a concave quadratic via AM-GM
    A=(1-p)*M+2*p
    B=(1-p)*ell/d
    C=p/(1+p)/(4*c*e)
    assert A>B*d and 1-C*y*y>0
    # r=(A-Bf0)/(1-C(y-f0)^2), AM-GM equality at f0
    f0=Q('.09')
    r=(A-B*f0)/(1-C*(y-f0)**2)
    H=A-B*y+r+B**2/(4*r*C)
    J=up(c*d/r)*H/2
    assert b*lo*U >= (b-h)*e
    V=2*(up((b-h)*U)+up((b*hi-(b-h))*R)+J)
    return V
if __name__=='__main__':
    for n in (50,500,5000):
        v,i=max((cell(Q(i,2*n),Q(i+1,2*n)),i) for i in range(n,2*n))
        print(n,i,float(v),float(58+27*(m*m+y*y+v*v)))
    assert v<Q('.576')
    assert 58+27*(m*m+y*y+Q('.576')**2)<Q('90.918')
    print("Bessel + sector bound, fixed b,c,d,e,U,h,y,m: certified below 90.918")
