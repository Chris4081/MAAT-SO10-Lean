"""Small independent rational checks for both free-variable probes and the shared-J exclusion."""
from fractions import Fraction as R
if not __debug__: raise RuntimeError("Enable assertions")
def vals(s):return [R(x) for x in s.split()]
def all_p(g2,K,s):
    # Stronger than checking 0<=p<=1 in these examples: check the whole quadratic.
    a=(2-K)*(1-s); b=K*(1-s)+(2-K)-g2; c=K-g2
    assert a>0 and 4*a*c>b*b
    return c-b*b/(4*a)
def third():
    b,c,d,U,R0,h,f,ce=vals('.21 .25 .14 .082 .0055 .198 .0989 .10555')
    s=ce**2/(c*(U+R0)); K=R(3,2)-f*f/(8*d*d)
    assert R('.45')**2-4*c*d*K==R(138121,112000000)
    assert R('.44')**2<=4*c*d*R('1.18')**2
    print('Third free g, Z: all-p margin', all_p(R('1.18')**2,K,s))
    # Bound X+Y+Z using tangent lines for each square root and for rho.
    # .4*L+.9165*rho <= .7, since (L-.5)^2+rho^2<=.25.
    p,x,y,z=vals('.325 .06274 .05687 .44746')
    assert R('.4')**2+R('.9165')**2<=1
    for L in (0,1):
        rho=(R('.7')-R('.4')*L)/R('.9165')
        upper=[4*(b-h)*U,4*b*R0*L,4*c*d*((1-p)*(1+rho)+2*p)*(1-p*s/(1+p))]
        bound=sum((w*w+u)/(2*w) for w,u in zip([x,y,z],upper))
        print('Third tangent endpoint',L,'strict upper',float(bound)+1e-14)
        assert bound<R('.568')
def fourth():
    a,b,c,d,e=vals('.309 .212 .254 .14 .085')
    U,R0,h,q,g=vals('.0796 .0054 .19 .985 1.17')
    P,Q,X,Y,Z=vals('.3135 .3224 .083 .059 .438')
    f,ce,L,rho,z=vals('.11 .105 .79 .40 .05')
    m,v,y=vals('.886 .58 .32')
    W=m*m+v*v+y*y
    S=ce**2/(c*e)
    assert a+b+c+d+e==1 and e==U+R0 and 4*a+3*b+2*c+d==R('2.52')
    assert P*P<=4*a*U and Q*Q<=4*d*h and m<=P+Q+q*c
    assert X*X<=4*(b-h)*U and Y*Y<=4*b*R0*L and (X+Y)**2<=4*b*e*L
    assert rho*rho<=L*(1-L) and Z*Z<=4*c*d*g*g
    assert v<=X+Y+Z and y<=2*ce+f and v*v+2*y*y<=(4-R('2.52'))**2/4
    assert W-v*v+v*v/320<=R(31,27)
    # K=1.38 is an auxiliary lower bound on each cap, not a proposed universal bound.
    F=f/d; K=R('1.38')
    assert F<=R(4,5) and 1-F*F>=(4*K-5)**2
    assert K<=1+rho and K<=R(3,2)-F*F/8 and 2*(K-1)**2<=1-F*F
    print('Fourth B, all-p margin including optimal line',all_p(g*g,K,S))
    k,u,x=vals('1.09 .086 .108')
    assert R('.223')**2<=z and R('1.962')**2<=4-3*z and 2*k<R('.223')+R('1.962')
    assert h<=(1-z)*b and u*u+Q**2/(2*(1-z))<=R(3,4)*(b-d)**2+2*b*d
    assert (q*c)**2<=k*k*(c*c-x*x)
    I=2*(R('.726')-R('.63'))**2+2*(R('.534')-R('.63'))**2+2*R(7291,27000000)
    assert I<= (u+x)**2 and I==R(100991,2700000)
    assert W==R('1.223796') and 58+27*W==R('91.042492')
    print('Fourth B, W, 972p2, inner variance', W,58+27*W,I)
third()
fourth()
