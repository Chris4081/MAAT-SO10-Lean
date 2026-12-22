from fractions import Fraction as R
from math import isqrt, comb
if not __debug__: raise RuntimeError("Enable assertions")
def up(x):return R(isqrt(int(x*10**24))+1,10**12)
def certify(fun,n,lo=R(0),hi=R(1),depth=0):
    # Reconstruct power coefficients on [lo,hi] by exact Lagrange interpolation.
    a=[R(0)]*(n+1)
    for i in range(n+1):
        poly=[fun(lo+(hi-lo)*i/n)]
        for j in range(n+1):
            if i==j: continue
            poly=[(n*x-j*y)/(i-j) for x,y in zip([0]+poly,poly+[0])]
        a=[x+y for x,y in zip(a,poly)]
    assert sum(a[k]*R(1,7)**k for k in range(n+1))==fun(lo+(hi-lo)/7)
    if min(sum(a[k]*R(comb(i,k),comb(n,k)) for k in range(i+1)) for i in range(n+1))>0:return 1
    assert depth<20
    mid=(lo+hi)/2
    return certify(fun,n,lo,mid,depth+1)+certify(fun,n,mid,hi,depth+1)
M=R('1.50015')
L=R('.8')
ell=R('.35')
r=ell**2/(M-L)
u=R('.0472')
total=2*u+R(5,18)*L+R(10,9)*(1-L)
for k,p,c in [(R('.9'),R(5,18),R('.197752')),(R('.7'),R(5,18),R('.198581'))]+[(R('.7'),R(10,9),R('.032394'))]*2:
    def h(a):
        den=k-r+r*a
        num=(M-1)*den-r*k*a
        return 4*p*num*den-((1-2*c-2*u*a)*den+p*num)**2
    assert k>r and M-1>r*k/(k-r) and p*(M-1)<1
    print('Bernstein leaves',certify(h,4))
    total+=c
print('diagonal budget',total)
assert total<1
def g(s):return L+(s+up(s*(s+4*L)))/2
for i in range(1000,2000):
    A=g(R(i+1,10000));B=g(R(2000-i,10000))
    assert M>A>=B and (M-A)*(M-B)>ell**2
print('middle sector, 1000 intervals OK')
b,c,d,e,U,h,y,f=map(R,'.212 .254 .14 .085 .079 .1825 .32 .09'.split())
eta=(y-f)/2
p=R('.096')
j=M*d-ell*f
Z=2*up(((1-p)*j+2*p*d)*(c-p*eta**2/((1+p)*e)))
assert (b-h)*e<b*L*U
BE=2*(up((b-h)*U)+up((b*L-b+h)*(e-U)))
print('upper bounds j/d, Z, BE, v:',*[float(t) for t in (j/d,Z,BE,Z+BE)])
assert Z<R('.425456') and Z+BE<R('.579993')
