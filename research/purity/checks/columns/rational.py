"""Exact audit. Construct the quartics in the power basis, then use de Casteljau."""
from fractions import Fraction as R
from math import comb,isqrt
from params import M,L,ell,z,rows,rats
import sympy as sy
if not __debug__:raise RuntimeError('Assertions required')
a=sy.Symbol('a')
def leaves(co,depth=0):
    if min(co)>0:return [min(co)]
    assert depth<20
    triangle=[co]
    while len(co)>1:
        co=[(x+y)/2 for x,y in zip(co,co[1:])]
        triangle.append(co)
    return leaves([u[0] for u in triangle],depth+1)+leaves([u[-1] for u in triangle[::-1]],depth+1)
def check(m,r,k,p,c,u):
    den=k-r+r*a
    num=(m-1)*den-r*k*a
    H=sy.Poly(4*p*num*den-((1-2*c-2*u*a)*den+p*num)**2,a,domain='QQ')
    assert H.degree()<=4 and k>r>0 and m-1>r and p>0
    return leaves([sum(R(H.nth(i))*R(comb(j,i),comb(4,i)) for i in range(j+1)) for j in range(5)])
for case in [2,0,1]:
    data=rows(case)
    p1,p2,p3,p4=[v[3] for v in data]
    assert p1<=p2<=p3==p4 and p3-p2<1 and len({v[-1] for v in data})==1
    total=p1*z+p2*(L-z)+p3*(1-L)+sum(v[4] for v in data)+2*data[0][-1]
    certs=[check(*v) for v in data]
    lens=list(map(len,certs))
    print(['low','high','Cloud'][case],lens,'budget',total,float(total),'min Bernstein',min(map(min,certs)))
    assert total<1
    if case==2:assert lens==[6,6,1,1] and total==R(8999689,9000000)
def up(x):
    y=R(isqrt(x.numerator*10**36//x.denominator)+1,10**18)
    assert (y-R(1,10**18))**2<=x<y*y
    return y
def g(x):return L+(x+up(x*(x+4*L)))/2
m0=R('1.50015')
det=[]
for i in range(1000):
    A=g(R(1001+i,10000));B=g(R(1000-i,10000))
    assert m0>A>=B
    det.append((m0-A)*(m0-B)-ell**2)
assert min(det)>0
slack=M**2-ell**2-(3*M/4+R(1,3))**2
assert slack>0
print('1000 intervals, min det lower bound',float(min(det)),'grid-free slack',slack,float(slack))
b,c,d,e,U,h,y,f,p=rats('.212 .254 .14 .085 .079 .1825 .32 .09 .096')
assert (b-h)*e<b*L*U
BE=2*(up((b-h)*U)+up((b*L-b+h)*(e-U)))
for m in (m0,M):
    j=m*d-ell*f
    Z=2*up(((1-p)*j+2*p*d)*(c-p*((y-f)/2)**2/((1+p)*e)))
    print('M',float(m),'j/d, Z, BE, v, margin',*[format(float(t),'.14f') for t in (j/d,Z,BE,Z+BE,R('.58')-Z-BE)])
    assert Z+BE<(R('.579992318328') if m==m0 else R('.5799'))
Z,p,q,t,T,g0,r,low,high=rats('.4253 .304 .295 1.008 1.045 2.57 .543 .0686 .095')
assert 4*d*(2*c-((y-low)/2)**2/e)<Z**2
assert 4*c*(R('1.5025')*d-ell*high)<Z**2
for f in (low,high):
    J=R('1.5025')*d-ell*f
    H=e*(1+p)/p*(c+t*t*((1-p)*J+2*p*d)-t*Z)
    A=e*(1+q)/q*(c+T*T*(J+q*d*r)-T*Z)
    val=4*H+(1+g0)*f*f+4*A/g0
    assert val<y*y
    print('f',float(f),'tangent bound y^2',float(val))
assert 2*(up((b-h)*U)+up((b*R('.803')-b+h)*(e-U)))+Z<R('.57997')
# Partial real J,F normalization and two purely scalar challenges.
f=R(264,3275);eta=R(392,3275);j=d*R(5937,4585)
assert 2*eta+f==y
scale=d/1834
assert 2*(12**2+22**2+17**2)==1834 and f==4*12*22*scale
assert j==scale*R((4*12)**2+(4*22+2*17)**2+4*22**2+16*17**2,10)
assert j+ell*f<M*d
def positive(A,B,C):
    return min(C,A)>0 and (B>=0 or B*B<4*A*C)
for tag,X,Y,Z,h in [('6A',*rats('.0965 .0579 .4256 .1825')),('6B',*rats('.1138 .0555 .4107 .171'))]:
    assert X+Y+Z==R('.58') and X**2/(4*U)<=b-h and X**2/(4*U)+Y**2/(4*(e-U))<=L*b
    assert positive(*[R(k) for k in sy.Poly(4*(j+a*(2*d-j))*(c+a*(c-eta**2/e))-(1+a)*Z**2,a).all_coeffs()])
    # r=d/2 is a hypothetical directional cost, not a simultaneous matrix witness.
    ok=positive(*[R(k) for k in sy.Poly(4*(j+a*d/2)*(c+a*(c-eta**2/e))-(1+a)*Z**2,a).all_coeffs()])
    print(tag,'passes BE and old weighted Z; passes directional family at 1/2:',ok)
    assert ok==(tag=='6B')
s,t=R(45,53),R(28,53)
assert s*s+t*t==1 and f*s<=d/2 and f*t<=d/2
assert j/d<=(L*12**2+R('1.4')*27**2)/(12**2+27**2)
assert f/(d*s)<=R(2*12*27,12**2+27**2)
p=R('.8185')
rmin=(Z**2/(4*(c-p/(1+p)*eta**2/e))-j)/(p*d)
smin=ell*f/(R('1.561')*d-j)
rmax=lambda x:x*x-(2*x*x-1)*f*x/d
assert rmax(R('.911'))<R('.4838041')<rmin<R('.5')
assert R('.757')<smin<s<R('.911')
print('6B s lower, r lower, r upper at s=.911',*[format(float(t),'.12f') for t in (smin,rmin,rmax(R('.911')))])
