"""Standard library only. Independent arithmetic, no calls to the incoming checker."""
from fractions import Fraction as F
from math import isqrt
if not __debug__: raise RuntimeError("Run without -O")
def vals(s):return tuple(map(F,s.split()))
def ceilroot(x):
    assert x>=0
    q=10**14
    r=isqrt((x.numerator*q*q)//x.denominator)
    u=F(r+1,q)
    assert u*u>=x and (u-1/F(q))**2<=x
    return u
a,b,c,d,e,m,y=vals('.309 .212 .254 .14 .085 .886 .32')
def old(lo,hi):
    ell,p,U,h=vals('.30 .23 .0796 .19')
    D=F(8,7)+ceilroot(F(4,21)**2+ell**2)
    K=1+ceilroot(lo*(1-lo))
    M=max(min(D,K+ell),(hi+K+ceilroot((hi-K)**2+4*ell**2))/2)
    assert M>=K and M>=hi and (M-hi)*(M-K)>=ell*ell
    assert (M>=K+ell or (M>=F(4,3) and (M-F(4,3))*(M-F(20,21))>=ell**2))
    assert b*lo*U >= (b-h)*e
    V=2*(ceilroot((b-h)*U)+ceilroot((b*hi-b+h)*(e-U)))
    A=(1-p)*M+2*p;B=(1-p)*ell/d;C=p/((1+p)*4*c*e)
    r=(A-B*F('.09'))/(1-C*F('.23')**2)
    assert A>B*d and 1-C*y*y>0 and r>0
    return V+ceilroot(c*d/r)*(A-B*y+r+B**2/(4*r*C))
for n in (50,500,5000):
    val,i=max((old(F(i,2*n),F(i+1,2*n)),i) for i in range(n,2*n))
    assert val<F('.576')
    print('Cloud grid, cells, index, v, 972p2',n,i,format(float(val),'.12f'),format(float(58+27*(val**2+m**2+y**2)),'.10f'))
# Tangent at the rational point, slope in Lambda is exactly zero.
p,t,xx,U,h=vals('.17 .151 .0837 .0796 .19')
yy=2*(e-U)*b/(t*(1-p)*F('.298'))
C=p/((1+p)*4*c*e)
B=(1-p)/(5*d)
f0=y-B*t*t/(2*c*d*C)
def bound(L):
    assert U/xx>(e-U)/yy
    return (xx+yy)/2+2*(U*(b-h)/xx+(e-U)*(b*L-b+h)/yy)+t*((1-p)*(F('1.7175')-F('.298')*L)+2*p-B*f0)+c*d/t*(1-C*(y-f0)**2)
assert bound(1)==bound(0)<F('.57550')
print('Affine envelope, exact v limit',bound(0),format(float(bound(0)),'.12f'))
print('At fixed m,y',format(float(58+27*(m*m+y*y+bound(0)**2)),'.10f'))
def allp(target,k,s):
    A=(2-k)*(1-s); B=k*(1-s)+(2-k)-target; C=k-target
    assert A>0 and 4*A*C>B*B
    return C-B*B/(4*A)
U,R,h,q,g,P,Q,X,Y,Z,v,f,ce,L,r,z,k,u,x=vals('.079 .006 .1825 1 1.14 .3124 .3196 .096 .057 .427 .58 .09 .115 .8 .4 .065 1.10 .09 .104')
assert a+b+c+d+U+R==1 and 4*a+3*b+2*c+d==F('2.52')
assert r*r==L*(1-L) and U+R==e and y==2*ce+f and v==X+Y+Z
x1=X**2/(4*U);x2=Y**2/(4*R)
assert x1<=b-h and x1+x2<=b*L and P**2<=4*a*U and Q**2<=4*d*h and m<=P+Q+q*c
assert h<=(1-z)*b and k<=(F('.254')+F('1.95'))/2 and F('.254')**2<=z and F('1.95')**2<=4-3*z
assert u*u+Q**2/(2*(1-z))<=F(3,4)*(b-d)**2+2*b*d and (q*c)**2<=k*k*(c*c-x*x)
assert F(100991,2700000)<=(u+x)**2
assert Z*Z<=4*c*d*g*g
s=ce**2/(c*e);K=F('1.325')
assert f/d<=F(48,73) and K<=(9*L+64*(1+r))/73
# Interpolated test and the optimized old product curve (f/d<4/5).
assert f/d<F(4,5) and (4*K-5)**2<=1-(f/d)**2
print('Fifth: Bessel slack, all-p minimum',b*L-x1-x2,allp(g*g,K,s))
print('Fifth: uniform slack for slope intercept and coefficient',(9*L+64*(1+r))/73-K,F(48,73)-f/d)
assert 58+27*(m*m+v*v+y*y)==F('91.042492')
print('Fifth: 972p2 = 91.042492 in the scalar relaxation')
for lo,hi,t,D,l in [vals('.307 .36 .18 1.864670 .3293282'),vals('.36 .49 .22 1.922 .34644'),vals('.49 .73 .40 2.26 .44424')]:
    target=F('1.2425');L0=F('2.5578')
    lim=max((D-l*L0-t*w)**2+w*w/2+(4-L0)**2/8 for w in (lo,hi))
    assert lim<target
    print('Global, endpoints',lo,hi,format(float(lim),'.10f'))
assert F(31,27)+F('.307')**2<target and 58+27*target==F('91.5475')
