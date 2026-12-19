"""Rational audit independent of Lean. Run without -O from this checkout."""
from fractions import Fraction as Q
from pathlib import Path
from random import Random
from itertools import combinations
from check_ninth import basis, calc, item, gram, tri

if not __debug__:
    raise RuntimeError("The audit requires Python assertions")
a = Q('0.08355109347883612')
b = Q('0.14786264428575807')


def certificate(name, lo, hi):
    """66 monomials in t_1,...,t_10,R, plus the linear term in W."""
    file = 'ElevenProducts.lean'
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
        for key,y in [('cl045',Q('0.45')),('cl025',Q(1,4)),('cl05',Q(1,2)),('cl075',Q(3,4))]:
            other[key]=(7-y)*(D-4*(1-y*y)*R*(n-R))-4*(1+y)*W
        value = sum(w*(other[k] if isinstance(k,str) else gaps[k[0]]*gaps[k[1]])
                    for w,k in terms)
        assert value == p-Q(981,500)*n*n
    for i in range(11):
        for j in range(i,11):
            check([int(k in (i,j)) for k in range(11)],0)
    check([0]*11,1)
    print(name,len(terms),'positive terms, 67 exact coefficient checks')


def trial(second):
    n=1
    if second:
        r,z,p,c=map(Q,('.548','.57','2.288504','-2.4'))
        t=[Q(x,1000) for x in [866]*2+[495]*4+[72]*4]
        w=[Q(x,10000) for x in [6950]*2+[7070]*4+[3655]*4]
        s0,s1,omega,gram,h=map(Q,('.028','.003','.442','.075408512','.58'))
        expected=(Q('1.499252'),Q('.71'))
    else:
        r,z,p,c=map(Q,('.543','.56','2.262304','-2.38'))
        t=[Q(x,1000) for x in [864,850,508,508,508,504,65,65,65,63]]
        w=[Q(x,1000) for x in [704]+[709]*5+[361]*3+[348]]
        s0,s1,omega,gram,h=map(Q,('.032','.004','.434','.078435168','.579'))
        expected=(Q('1.486152'),Q('.71'))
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
    K=Q('.03')-energy/C**2
    kappa=288*K/(9-8*K*m)
    assert energy<Q('-.00036')
    print("scalar witness only, N P C energy",m,P,C,energy)
    print("thresholds of this tuple only (rounded)",float(K),float(kappa))


def square_bounds():
    A=a*Q('1.962')
    m1=3-9/(3+A)-b*b/(4*Q('0.03517'))
    m2=3-8*b*b/Q('1.16')-(3+b*b/9)**2/(3+A)
    assert min(m1,m2)>0
    print("strict completion margins (display rounded)",float(m1),float(m2))
    H=Q('.126')
    assert Q('.703')>4*H*(1-H)==Q('.440496')
    assert 4*H-Q(2,5)*H*H==Q('.4976496')
    assert 4*H-Q(6,5)*H*H==Q('.4849488')
    f=lambda h: 4*h-Q(6,5)*h*h
    assert f(Q('.188'))<Q('.71')<f(Q('.189'))
    # Degree-two Bernstein test on the triangle b >= g/4, c,d >= 0.
    H,g=Q('.193'),Q('.35')
    def budget(c,d):
        b=H-2*c-3*d
        a=1-b-c-d
        return (Q('.65')*4*a*b+Q('1.52')*4*a*c+Q('2.7')*4*a*d+
                (1+Q(25,13)-Q('1.5'))*Q(4,3)*b*b+
                Q('2.7')*(b+Q('1.8')*c)**2+Q('.35')*g)
    corners=[(0,0),((H-g/4)/2,0),(0,(H-g/4)/3)]
    coef=[budget(*pt) for pt in corners]
    for i,j in combinations(range(3),2):
        mid=[Q(x+y,2) for x,y in zip(corners[i],corners[j])]
        coef.append(2*budget(*mid)-(coef[i]+coef[j])/2)
    assert max(coef)<Q('.699')
    print("retuned case rejected, largest Bernstein coefficient",max(coef))
    a0,b0,c0,d0,m1,m2,m3,u,v=map(Q,(
        '.831','.128','.035','.006','.4035','.2265','.08','.02','.021'))
    assert a0+b0+c0+d0==1 and b0+2*c0+3*d0==Q('.216')
    assert m1+m2+m3==Q('.71') and 7*m1+6*m2+5*m3==Q('4.5835')
    assert m1<4*a0*b0 and 3*u<4*b0*b0
    assert (5*v-18*b0*c0)**2<36*c0*c0*(9*b0*b0-5*u)
    for m,j,k in [(m2,c0,u),(m3,d0,v)]:
        assert (m-4*a0*j-k)**2<16*a0*j*k
    print("second case passes sector tests and residual scaling for every real parameter")


def norm(x):
    return sum(v*v for v in x.values())


def wedge(x,y):
    out={}
    for i,a0 in x.items():
        for j,b0 in y.items():
            idx=tuple(sorted(i+j))
            if len(set(idx))==len(idx):
                sign=(-1)**sum(s>t for s in i for t in j)
                out[idx]=out.get(idx,0)+sign*a0*b0
    return out


def controls():
    rng=Random(62537)
    assert norm(wedge({(0,1,2,3):1},{(4,5):1}))==1
    for _ in range(100):
        x={k:rng.randint(-3,3) for k in combinations(range(7),4)}
        for deg in (1,2,3):
            y={k:rng.randint(-3,3) for k in combinations(range(7),deg)}
            assert norm(wedge(x,y))<=norm(x)*norm(y)
    def pair_field(k):
        pairs=[(2*i,2*i+1) for i in range(k)]
        return {i+j:1 for i,j in combinations(pairs,2)},dict.fromkeys(pairs,1)
    x,y=pair_field(4)
    assert norm(wedge(x,y))==36>norm(x)*norm(y)==24
    print("300 product tests in dimension seven, equality for disjoint blades")
    print("dimension-eight control fails with 36 > 24 as expected")
    X,_=pair_field(5)
    X=dict.fromkeys(basis,0)|X
    T=gram([[item(X,(i,),j) for j in tri] for i in range(10)])
    assert all(T[i][j]==4*(i==j) for i in range(10) for j in range(10))
    N,D,P,W,*_=calc(X)
    assert N==10 and W==180 and Q(4*N*12-W,12**2)==Q(25,12)
    print("isotropic pair field, maximum possible correction at most 25/12")
    for size in (0,2,12,65,210):
        for _ in range(12):
            x={k:rng.randint(-4,4) for k in rng.sample(basis,size)}
            y=wedge(x,x)
            n,w=norm(x),norm(y)
            t=[sum(v*v for k,v in x.items() if i in k) for i in range(10)]
            inc=[sum(v*v for k,v in y.items() if i in k) for i in range(10)]
            for J in combinations(range(10),3):
                h=sum(t[i] for i in J)
                l=8*w-sum(inc[i] for i in J)
                assert 5*w<=20*n*h-6*h*h and 13*w-l<=24*n*h
                if 2*h<=n:
                    assert l-6*w<=4*h*(n-h)
    print("7200 integer coordinate cuts including the zero field and dense fields")


if __name__=='__main__':
    points=list(map(Q,('0','.22','.26','.30','.44')))
    for j in range(4):
        certificate('eleven_'+str(j),points[j],points[j+1])
    square_bounds()
    for second in (False,True):
        print("LastThree" if second else "Retuned (before the weighted exclusion)")
        trial(second)
    controls()
