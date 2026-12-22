"""Independent rational checker. Decimal proposals are parsed as exact rationals.
Only search for optional odd multipliers uses floats. No floating-point comparison is accepted as evidence.
"""
from fractions import Fraction as R
from math import sqrt,isqrt
from pathlib import Path
from functools import lru_cache
from collections import Counter
import sys
if not __debug__:raise RuntimeError('Assertions required')
def floorroot(x):
    x=R(x)
    w=10**22
    a=isqrt((x.numerator*w*w)//x.denominator)
    assert a*a*x.denominator<=x.numerator*w*w<(a+1)**2*x.denominator
    return R(a,w)
def ceilroot(x):return floorroot(x)+R(1,10**22)
def odd_proposal(r,la,rho,u):
    # Approximate multipliers only. Four arbitrary rationals with p,C positive suffice.
    r,la,rho,u=map(float,(r,la,rho,u))
    d=1-r
    fl=0;fh=d
    for _ in range(34):
        f=(fl+fh)/2; v=sqrt(max(0,d*d-f*f))
        M=.75-r*d+(sqrt(5/6)*r+sqrt(1.5)*v)**2
        x=min(sqrt(r*d),sqrt(M/(2+4*(rho/u)**2)))
        C=rho/(2*sqrt(max(1.e-24,M-2*x*x)))
        p=max(1e-10,sqrt(1.25)*v/r)
        G=1.5+1.25/p
        if la>2*C*G*f:fl=f
        else:fh=f
    return tuple(R(str(z)) for z in [C,p,x,f])
@lru_cache(None)
def odd_rows(la,rho,z):
    u=2*ceilroot(1-z)
    out=[]
    for i in range(32):
        r=R(2*i+1,64)
        C,p,x,f=odd_proposal(r,la,rho,u)
        assert C>0 and p>0
        G=R(3,2)+R(5,4)/p
        for v in [R(i,32),R(i+1,32)]:
            w=1-v
            tau=(r*w+(1-r)*v)/(2*floorroot(r*(1-r)))
            A=R(3,4)-v*w+(R(5,6)+p)*v*v+G*w*w
            val=C*(A+2*x*x+G*f*f)+rho**2/(4*C)+max(0,u-4*C*x)*tau+max(0,la-2*C*G*f)*w
            out.append((v,val))
    return out
def even(s,la,rho,z,j,aux):
    w,C,q,l=aux
    assert 0<w<1 and C>0 and j>0 and 0<=z<=R(1,3)
    K2=(2-z+ceilroot(z*(4-3*z)))/2
    P=s*s/K2+(2*s-1)**2/w
    B=4*(1-s)**2/(1-w)
    b=la*(s*j+(1-s)/j)
    L=s*s+R(4,3)*(2*s-1)**2/w+B
    return C*(L+P*q*q+B*l*l)+rho**2/(4*C)+max(0,s-2*C*P*q)*ceilroot(K2)+max(0,b-2*C*B*l)
def check(path):
    lines=iter(Path(path).read_text().splitlines())
    counts=Counter()
    slacks={'odd':R(10),'even':R(10)}
    def branch(a,b,z,Z,d,D):
        key=next(lines).split()
        counts[key[0]]+=1
        if key==['L']:
            branch(a,(a+b)/2,z,Z,d,D);branch((a+b)/2,b,z,Z,d,D)
        elif key==['D']:
            branch(a,b,z,Z,d,(d+D)/2);branch(a,b,z,Z,(d+D)/2,D)
        elif key==['Z']:
            branch(a,b,z,(z+Z)/2,d,D);branch(a,b,(z+Z)/2,Z,d,D)
        else:
            assert len(key)==2 and key[0]=='Y'
            la=(a+b)/2
            cap=min(floorroot(R(31,27)*(1+la*y)**2/(1+y*y)) for y in [a,b])
            assert R(31,27)*la**2<=cap**2 and 0<cap<=R(13,10)
            spans=[]
            for _ in range(int(key[1])):
                rho,sig,mode,j,*aux,l,h=map(R,next(lines).split())
                assert mode==0 and len(aux)==8 and 0<=l<h<=1 and rho>0
                spans.append((l,h));counts['cells']+=1
                A=min(cap+rho*floorroot(R(8,9)*x-R(5,12)*x*x)-sig*(R(4,3)+x) for x in [d,D])
                assert A>0
                for s,t in [(l,aux[:4]),(h,aux[4:])]:
                    v=even(s,la,rho,Z,j,t)
                    gap=A+(4-2*s)*sig-(1-s)/A-v
                    assert gap>0,('even',counts['cells'],float(gap),s)
                    slacks['even']=min(slacks['even'],gap);counts['even']+=1
                for r,v in odd_rows(la,rho,z):
                    gap=A+(3-2*r)*sig-v
                    assert gap>0,('odd',counts['cells'],float(gap),r)
                    slacks['odd']=min(slacks['odd'],gap);counts['odd']+=1
            prev=R(0)
            for l,h in sorted(spans):
                assert l==prev
                prev=h
            assert prev==1
    branch(R(0),R(33,50),R(0),R(1,3),R(1,50),R(23,75))
    assert next(lines,None) is None
    print('covered',dict(counts))
    for k,v in slacks.items():
        print(k,'minimum slack >',v.numerator*10**10//v.denominator,'/ 10^10')
        assert v>R(2,1000)
    print('Rational certificate verified')
if __name__=='__main__':check(sys.argv[1] if len(sys.argv)>1 else Path(__file__).with_name('cover.txt'))
