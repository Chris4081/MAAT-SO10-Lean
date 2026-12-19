"""Rational audit independent of Lean. Run without -O from this checkout."""
from fractions import Fraction as Q
from pathlib import Path
from random import Random
from itertools import combinations
from check_ninth import basis
from check_eleventh import norm, wedge

if not __debug__:
    raise RuntimeError("The audit requires Python assertions")
a = Q('0.08355109347883612')
b = Q('0.14786264428575807')


def certificate(name, lo, hi):
    """66 monomials in t_1,...,t_10,R, plus the linear term in W."""
    file = 'TwelveProducts.lean'
    src = (Path(__file__).resolve().parents[1]/'MAATSO10'/file).read_text()
    lines = src.split('theorem '+name+' ')[1].split('linear_combination\n')[1].split('\n\n')[0]
    terms = []
    for line in lines.splitlines():
        weight, atom = line.strip().removesuffix(' +').split(' * ', 1)
        w = Q(weight.strip('()'))
        assert w > 0
        if atom.startswith('(sq_nonneg'):
            key = 'square'
        elif atom.startswith('(mul_nonneg'):
            key = tuple(9 if v == 'lo' else int(v[1:]) for v in atom.strip('()').split()[1:])
            assert len(key) == 2
        else:
            key = atom
        terms.append((w, key))
    def check(v, W):
        t, R = v[:10], v[10]
        n = Q(sum(t),4)
        D = 4*n*n-sum(x*x for x in t)
        p = 2*D-W
        gaps = [x-y for x,y in zip(t,t[1:])] + [
            t[-1],n-t[0],2*n+R-sum(t[:3]),3*n+R-sum(t[:5]),R-lo*n,hi*n-R]
        other = dict(square=n*n, cap=6*t[0]*(n-t[0])+(n-t[0])**2-W,
                     tail6=6*sum(x*(n-x) for x in t[6:])-2*W,
                     dim9=D+(4*n+6*t[0]-8*t[9])*t[9]-2*W)
        H=sum(t[7:])
        other['last3']=4*n*H-Q(6,5)*H*H-W
        other['last4']=Q('2.2')*n*sum(t[6:])-W
        for key,y in [('cl045',Q('0.45')),('cl025',Q(1,4)),('cl05',Q(1,2)),('cl075',Q(3,4))]:
            other[key]=(7-y)*(D-4*(1-y*y)*R*(n-R))-4*(1+y)*W
        value = sum(w*(other[k] if isinstance(k,str) else gaps[k[0]]*gaps[k[1]])
                    for w,k in terms)
        assert value == p-Q(983,500)*n*n
    for i in range(11):
        for j in range(i,11):
            check([int(k in (i,j)) for k in range(11)],0)
    check([0]*11,1)
    print(name,len(terms),'positive terms, 67 exact coefficient checks')


def failed_trial():
    n=1
    r,z,p,c=map(Q,('.5532','.499','2.28569184','-2.376'))
    t=list(map(Q,['.7288']*4+['.3195','.2797','.231','.196','.0293','.0293']))
    w=list(map(Q,['.89']*4+['.872','.8875','.8805','.799','.1705','.1705']))
    s0,s1,omega,gram,h=map(Q,('.0748','.00005','.431','.144516061952','.64774'))
    expected=Q('1.60159592'),Q('.9175')
    R=r*r
    q=n-R
    D=4-sum(x*x for x in t)
    W=2*D-p
    assert (D,W)==expected and 4*W<=3*D
    assert sum(t)==4 and t==sorted(t,reverse=True) and sum(w)==8*W
    assert sum(t[:3])<=2+R and sum(t[:5])<=3+R
    assert 8*R*q<=p and 5*q<=4*p and 5*(2-4*R)<=4*p
    assert abs(z)<=q and Q(4,5)**2<=q and abs(c)<=3*r*q+Q('3.85')*q*Q(4,5)
    assert 7*max(0,abs(c)-3*r*q)**2<=85*q*(p-8*R*q)
    assert 77*((abs(c)-3*r*z)**2+q*z*z)<=680*q*(p-Q(20,3)*R*q-Q(4,3)*R*z)
    assert p>=Q(55,32) and p>=Q(33,20) and D>=Q(11,8)
    assert p>=D+4*R*(3*abs(z)-2*q)
    assert W<=Q(15,16)*D+R*(Q(25,2)*q-Q(65,4)*abs(z)) and W<=7*(p-8*R*q)
    for x,y in zip(t,w):
        f=x*(1-x)
        assert 0<=x<=1 and 0<=y<=W and y<=6*f and W-y<=(1-x)**2
        assert 8*(W-y)<=4*(D-f)
    for k in (6,7):
        H=sum(t[k:])
        assert (8-k)*W<=6*H-Q(6,10-k)*H*H
    assert all(2*(W-y)<=D-(8-6*t[0])*x+4*x*x for x,y in zip(t,w))
    assert all(y<=4*x*(1-x)+min(w) for x,y in zip(t,w))
    s2=q-s0-s1
    assert s2>=abs(z)
    delta=R*(4*q+4*s0+2*s1)
    cross=W-4*R*s0-omega
    DZ=D-delta
    assert (W+4*R*s0-omega)/4==gram
    # Both upward quadratics have negative discriminants, including t outside [-1,1].
    d1=cross**2-16*R*s0*omega
    d2=(4*cross)**2-4*(3*delta-16*R*s0)*(3*DZ-4*omega)
    assert 3*delta>16*R*s0>0 and max(d1,d2)<0
    print("negative discriminants for Wt and 3Dt-4Wt",d1,d2)
    S=sum(t[:3])
    b0,b4,b6=2-S+R,S-3*R,2*R
    assert min(b0,b4,b6)>0
    assert b0>=b4*h**4/3+b6*h**6
    assert 9*(4*b4*h/3+2*b6*h**3)**2>20*W
    mean=R+s2/2+s1/4
    cap=s2*s2-z*z+s1*(s2+s1)+2*s1*(s0+3*s2)
    gap=max(4*(hi-mean)*(mean-lo) for hi,lo in zip(t,t[1:]))
    assert gap<=cap
    print("extra spectral test sign and exact slack",gap<=cap,cap-gap)
    for J in combinations(range(10),3):
        H=sum(t[i] for i in J)
        L=8*W-sum(w[i] for i in J)
        if 2*H<=n:
            assert L-6*W<=4*H*(n-H)
        assert W<=4*H-Q(6,5)*H**2
        assert 13*W-L<=24*H
    print('120 coordinate triples pass the projected inequalities')
    L=Q(39,40)
    m=L*L
    C=c*L**3
    P=p*m*m
    energy=3*(m-1)**2+a*P+b*C+Q('.03')*C*C
    assert energy<Q('-.00023')
    print("failed trial, N P C energy",m,P,C,energy)
    for J in combinations(range(10),4):
        assert W<=Q('2.2')*sum(t[i] for i in J)
    for J in combinations(range(10),5):
        assert W<=2*sum(t[i]*(1-t[i]) for i in J)
    # Minimum 7+3 split, squared masses and residual blocks
    c3,d3,u3,v3,m1,m3=map(Q,('.0092','.00018','.074','.0115','.711','.016'))
    b3=sum(t[7:])-2*c3-3*d3
    a3=1-b3-c3-d3
    m2=W-m1-m3
    assert m1-m3==sum(w[:7])-6*W and m1<=4*a3*b3
    assert 3*u3<=4*b3*b3 and (5*v3-18*b3*c3)**2<36*c3*c3*(9*b3*b3-5*u3)
    assert (m2-4*a3*c3-u3)**2<=16*a3*c3*u3
    assert (m3-4*a3*d3-v3)**2<=16*a3*d3*v3
    # Minimum 6+4 split, twice the cross product J, then squared norms.
    B,C,D3,E,q4=map(Q,('.13','.1763','.001','0','.0253'))
    H=sum(t[6:]);u=B+C+D3+E;A=1-u
    assert H==B+2*C+3*D3+4*E
    assert W<=6*A*(H-u)+Q('5.4')*u*u
    assert W<=2*A*H+Q('5.4')*u*u+(Q('3.6')*H-A-Q('3.6')*B)*B
    assert 5*q4<=9*B*B
    M2=Q('.735')
    M4=sum(w[6:])-3*W+M2
    M3=W-M2-M4
    assert min(M2,M3,M4)>=0
    assert (M2-4*A*C-q4)**2<=16*A*C*q4
    v=Q('.169')
    assert v<=Q('1.8')*u*u
    assert (W-M2-4*A*(D3+E)-(v-q4))**2<=16*A*(D3+E)*(v-q4)
    assert q4>B*B
    print("trial fails the analytic symplectic Gram test q <= b^2:",q4,">",B*B)


def optimize(h,r,cap):
    # N=1. Replace H by h. b >= max(0,2u-h). Lower and upper envelope.
    u0=(Q('10.8')*h-1)/Q('13.4')
    A=lambda u:6*(1-u)*(h-u)+Q('5.4')*u*u
    B=lambda u,b:2*(1-u)*h+Q('5.4')*u*u+(Q('3.6')*h-1+u-Q('3.6')*b)*b
    F=lambda u:B(u,(Q('3.6')*h-1+u)/Q('7.2'))
    G=lambda u:B(u,2*u-h)
    assert 0<u0<r<h
    assert (G(r+1)-G(r-1))/2>0 and G(1)-2*G(0)+G(-1)<0
    top=max(F(0),F(u0),G(r),A(r),A(h))
    low=min(A(r),G(r))
    assert 0<=2*r-h<=(4*r-h)/3
    assert low<=top<cap and top-low<Q('0.00000002')
    print("two scalar bounds, h",float(h),"bracket (rounded)",float(low),float(top))


def coordinates():
    for sgn in (1,-1):
        field={(0,1,2,3):1,(4,5,6,7):1,(0,1,4,6):1,(2,3,5,7):sgn}
        assert norm(wedge(field,field))==(2-2*sgn)**2
    print("degree-two interference control: 0 and 16 for opposite signs")
    rng=Random(62067)
    for j in range(60):
        x={k:rng.randint(-3,3) for k in rng.sample(basis,[1,7,30,110,210][j%5])}
        W=norm(wedge(x,x))
        n=norm(x)
        t=[sum(v*v for k,v in x.items() if i in k) for i in range(10)]
        for F in combinations(range(10),4):
            assert 5*W<=11*n*sum(t[i] for i in F)
        for F in combinations(range(10),5):
            H=sum(t[i] for i in F)
            assert W<=2*sum(t[i]*(n-t[i]) for i in F)
            assert 5*W<=10*n*H-2*H*H
            if j<10:
                U={i:v for i,v in x.items() if set(i)&set(F)}
                a=n-norm(U)
                v=sum(z*z for i,z in U.items() if len(set(i)&set(F))>=3)
                assert W<=6*a*v+3*norm(wedge(U,U))
        B={k:v for k,v in x.items() if sum(i>=6 for i in k)==1}
        assert norm(wedge(B,B))<=norm(B)**2
    print("12600 four-axis and 15120 five-axis tests, including 2520 refined five-axis checks")


if __name__=='__main__':
    pts=list(map(Q,('0','.22','.24','.25','.255','.26','.28','.31','.44')))
    for j in range(8):
        certificate('twelve_'+str(j),pts[j],pts[j+1])
    A=a*Q('1.966')
    margins=3-9/(3+A)-b*b/(4*Q('0.0351')),3-8*b*b/Q('1.1575')-(3+b*b/9)**2/(3+A)
    assert min(margins)>0
    print("strict margins",*map(float,margins))
    for args in [('.288','.19482638','.655096'),('.295','.19902425','.675144'),
                 ('.30707','.20620829','.709998')]:
        optimize(*map(Q,args))
    failed_trial()
    coordinates()
