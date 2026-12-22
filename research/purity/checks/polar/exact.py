"""Rational checks for the fixed 6B data, no floating-point predicates."""
from fractions import Fraction as Q
if not __debug__: raise RuntimeError("Run without -O")
L,K,l,M=map(Q,['.8','1.4','.35','1.561'])
assert (M-L)*(M-K)>l*l and (M-Q(4,3))*(M-Q(20,21))>l*l
j,f=Q(5937,4585),Q(528,917)
C=(M-j)/(l*f)
a=Q('.9133')
assert Q('.7')<a<C<2*Q('.7')
assert a*a+(C-a)**2<1
assert j+l*f*Q(73,53)>M
# For x=s-a, coefficients of x,x²,x³ in r(a+x) are all negative.
assert 2*a-6*f*a*a+f<0 and 1-6*f*a<0 and -2*f<0
r=a*a-(2*a*a-1)*f*a
assert r<Q('.482714')
b,c,d,e,U,R,h,q=map(Q,['.212','.254','.14','.085','.079','.006','.171','.8185'])
eta=Q(392,3275)
assert d*f+2*eta==Q('.32') and U+R==e
B=c-q/(1+q)*eta**2/e
assert B>0
rmin=(Q('.4107')**2/(4*d*B)-j)/q
assert rmin>Q('.4838041')
z=Q('.410592')
assert 4*d*(j+q*Q('.482714'))*B<z*z
x=b-h
assert 0<x<b*L and x*e<b*L*U
X,Y=Q('.113825'),Q('.055556')
assert 4*x*U<X*X and 4*(b*L-x)*R<Y*Y
assert X+Y+z==Q('.579973')<Q('.58')
for n,v in [('s+t cap',C),('r cap',r),('r needed',rmin),('v cap',X+Y+z)]:
    print(n,v,float(v))
a1,a2=Q('1.388'),Q('.216')
assert a1>a2>0 and a1*x+U/a1+a2*(b*L-x)+R/a2<Q('.169380')
