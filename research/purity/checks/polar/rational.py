"""Exact controls by rational enclosure, with no numerical optimization in the checks."""
from fractions import Fraction as R
from math import isqrt
if not __debug__:raise RuntimeError('Assertions required')
def nums(s):return [R(t) for t in s.split()]
def root(x):
    N=10**22
    a=R(isqrt(x.numerator*N**2//x.denominator),N)
    b=a+R(1,N)
    assert a*a<=x<b*b
    return a,b
def show(name,*v):print(name,*(format(float(r),'.12f') for r in v))
m,l,d,c,e,eta=nums('1.561 .35 .14 .254 .085 392/3275')
J,F=nums('5937/4585 528/917')
assert (m-R('.8'))*(m-R('1.4'))>l*l and (m-R(4,3))*(m-R(20,21))>l*l
A=(m-J)/(l*F)
s0=(A+root(2-A*A)[0])/2
assert A==R(244037,184800) and s0>R('.9133')
r=s0*s0-(2*s0*s0-1)*F*s0
assert 2*s0-6*s0*s0*F+F<0 and 1-6*s0*F<0
p=R('.8185')
fac=4*d*(c-p/(1+p)*eta**2/e)
z=root((J+p*r)*fac)[1]
v=z+2*(root(R('.041')*R('.079'))[1]+root(R('.1286')*R('.006'))[1])
assert v<R('.579973') and z<R('.410592') and r<R('.482714')
show('Cloud independent s lower, r upper, Z upper, v upper',s0,r,z,v)
assert R(241,185)+l*R(24,37)==R(283,185)>R('1.4995')
# New cut. The constants controlling the ellipse are evaluated independently.
m,b,U,h=nums('.886 .212 .079 .171')
q=(m-2*root(R('.309')*U)[1]-2*root(d*h)[1])/c
T=(1+root(3*(q*q-1))[0])/2
assert T>R('.746')
A,B,H,K=nums('1.388 .231 .24 .096')
r0=R('.746');X=R('.5')-R('.0792')+R('.0792')*(2*r0-1)
assert X==R('.4597664') and (H-K)*R('.1584')+c*d*(1/H-1/K)<0
ellipse=root((B*b)**2+K*K)[1]/2
assert ellipse<R('.053885')
v=(A-B)*(b-h)+U/A+(e-U)/B+B*b/2+K+ellipse+(H-K)*X+c*d*(r0/H+(1-r0)/K)
score=58+27*(m*m+v*v+R('.32')**2)
assert v<R('.57553') and score<R('90.904')
show('free q lower, top mass lower, v upper, score upper',q,T,v,score)
# Seven. Check the two continuous families by positive quadratic minima.
a,b,c,d,e,U,h,fd,J,s,t,r,eta,Z,g,y,m,v=nums('.32865 .1794 .27045 .1263 .0952 .089 .15227 .609 1.28 1200/1201 49/1201 .318 .13885 .40975 1.109 .34 .8896 .5617')
assert a+b+c+d+e==1 and 4*a+3*b+2*c+d==R('2.52')
f=fd*d;u=(y*y-4*eta*eta-f*f)/(4*f)
assert abs(u)<eta and s*s+t*t==1 and 0<t<s
assert fd*s<R('.61') and fd*t<R('.39')
assert fd*(s+t)<R(20,29) and J<(4*R('.8')+25*R('1.4'))/29
assert J+l*fd<R('1.4995')
assert r<(t*root(R('.21')*R('.61'))[0]+s*root(R('.79')*R('.39'))[0])**2
for k,z,p in [(2-J,g*g,eta**2/(c*e)),(r,Z**2/(4*c*d),u*u/(c*e))]:
    A,B,C=k*(1-p),k+J*(1-p)-z,J-z
    assert A>0 and B*B<4*A*C
    show('all slopes vertex, minimum',-B/(2*A),C-B*B/(4*A))
score=58+27*(m*m+v*v+y*y)
assert score==R('91.00736635')
q=R('.523')
need=(Z**2/(4*d*(c-q/(1+q)*u*u/e))-J)/q
show('7 signed u, necessary r lower, scalar score',u,need,score)
# A separate partial field witness via the intermediate value theorem.
def bracket(p):
    la,ha=root(p*p-(fd*s)**2)
    lb,hb=root((1-p)**2-(fd*t)**2)
    a0,a1=(p-ha)/2,(p-la)/2
    b0,b1=(1-p-hb)/2,(1-p-lb)/2
    low=1-R('.2')*a1-R('.8')*b1+R('.8')*root((p-a1)*(1-p-b1))[0]
    high=1-R('.2')*a0-R('.8')*b0+R('.8')*root((p-a0)*(1-p-b0))[1]
    return low,high
left=bracket(R('.68'))[1]
right=bracket(R('.69'))[0]
assert left<J<right
show('partial J,F endpoint upper, endpoint lower, maximum projected mass there',left,right,R('.2')*s*s+R('.8')*t*t)
assert R('.2')*s*s+R('.8')*t*t<need
for A,B,L,w in [(R('1.598'),R('.717'),R('.2383'),fd*s),(R('1.77'),R('.684'),R('.2'),R('.626'))]:
    assert t*A<s*B and t/A<s/B
    m=(t*(A*L+w/A)+s*(B*(1-L)+(1-w)/B))/2
    assert m*m<R('.56119')**2<R('.3149374')<need
    show('excluded lambda, omega, upper r',L,w,m*m)
