"""Rational audit independent of Lean. Run without -O from this checkout."""
from fractions import Fraction as Q
from pathlib import Path
from random import Random
from check_ninth import basis, calc, inner, item, gram, tri

if not __debug__:
    raise RuntimeError("The audit requires Python assertions")
a = Q('0.08355109347883612')
b = Q('0.14786264428575807')


def certificate(name, lo, hi):
    """66 monomials in t_1,...,t_10,R, plus the linear term in W."""
    file = 'TenProducts.lean'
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
                     tail7=6*sum(x*(n-x) for x in t[7:])-W,
                     dim9=D+(4*n+6*t[0]-8*t[9])*t[9]-2*W)
        x=Q(4,9)
        H=n-(1-x*x)/2*sum(t[:3])+(1-3*x*x+2*x**3)/2*R
        other['triple']=Q(9,5)*H*H-x**3*W
        for key,y in [('cl025',Q(1,4)),('cl05',Q(1,2)),('cl075',Q(3,4))]:
            other[key]=(7-y)*(D-4*(1-y*y)*R*(n-R))-4*(1+y)*W
        value = sum(w*(other[k] if isinstance(k,str) else gaps[k[0]]*gaps[k[1]])
                    for w,k in terms)
        assert value == p-Q(389,200)*n*n
    for i in range(11):
        for j in range(i,11):
            check([int(k in (i,j)) for k in range(11)],0)
    check([0]*11,1)
    print(name,len(terms),'positive terms, 67 exact coefficient checks')



def cloud_old():
    R=Q('0.56')**2
    A=R*(1-R)
    D=Q(19,12)
    def bound(t):
        return (7-t)*(D-4*(1-t*t)*A)/(4*(1+t))
    def match(t):
        return A*(4-t)*(1+t)**2
    assert match(Q('0.43677138'))<D<match(Q('0.43677139'))
    assert bound(Q(1,2))==Q(57133063,56250000)
    W=bound(Q('0.4368'))
    assert W<Q('1.012470966')<Q(7,6)
    assert a*(2*D-W)-2*b+Q('0.12')>Q('0.004260117')
    cap=Q(9,320)*(64-30*Q(9,4)+27*R)**2
    assert cap==Q('0.693930258')
    print("old tuple, W bounds", bound(Q(1,2)), W, cap)
    A=a*Q('1.945')
    m1=3-9/(3+A)-b*b/(4*Q('0.0355'))
    m2=3-8*b*b/Q('1.17')-(3+b*b/9)**2/(3+A)
    assert min(m1,m2)>0
    print("strict completion margins (display rounded)",float(m1),float(m2))


def trial(further):
    n=1
    if further:
        r,z,p,c=map(Q,('.543','.56','2.262304','-2.38'))
        t=[Q(x,1000) for x in [858]*2+[504]*4+[142,42,42,42]]
        w=[Q(x,1000) for x in [709]*7+[239]*3]
        s0,s1,omega,gram,h=map(Q,('.032','.004','.434','.078435168','.583'))
        expected=(Q('1.486152'),Q('.71'))
    else:
        r,z,p,c=map(Q,('.555','.57','2.268884','-2.4'))
        t=[Q(x,1000) for x in [722]*4+[330]*2+[276,86,45,45]]
        w=[Q(x,1000) for x in [947]*7+[461,255,255]]
        s0,s1,omega,gram,h=map(Q,('.11','.005','.37','.17888275','.672'))
        expected=(Q('1.609442'),Q('.95'))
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
    assert (gap<=cap)==further
    print("extra spectral test sign and exact slack",gap<=cap,cap-gap)
    L=Q(39,40)
    m=L*L
    C=c*L**3
    P=p*m*m
    energy=3*(m-1)**2+a*P+b*C+Q('.03')*C*C
    K=Q('.03')-energy/C**2
    kappa=288*K/(9-8*K*m)
    assert energy<Q('-.00184416')
    print("scalar witness only, N P C energy",m,P,C,energy)
    print("thresholds of this tuple only (rounded)",float(K),float(kappa))


def block_check(x, r, s):
    # The paper argument uses an arbitrary adapted frame. This tests the
    # actual second moment, before applying a lower bound from the spectrum.
    T=gram([[item(x,(i,),j) for j in tri] for i in range(10)])
    z=calc(x)[5]
    s0,s1,s2=s
    mean=r*r+Q(s2,2)+Q(s1,4)
    exact=sum((T[i][j]-(mean if i==j else 0))**2 for i in range(4) for j in range(10))
    assert exact<=s2*s2-z*z+s1*(s2+s1)+2*s1*(s0+3*s2)
    cross=sum(T[i][j]**2 for i in range(4) for j in range(4,10))
    assert cross<=2*s1*(s0+3*s2)
    assert sum(T[i][i] for i in range(4))==4*mean


def controls():
    e=basis[0]
    x=dict.fromkeys(basis,0)
    x[e]=x[(0,1,2,4)]=1
    N,D,P,W,*_=calc(x)
    assert (N,D,P,W)==(2,0,0,0) and 12*W>13*(D-3)
    print("tangent control violates the half-scale cut as expected")
    rng=Random(6013)
    count=0
    for j in range(12):
        z={k:rng.randint(-2,2) if len(inner.intersection(k))<3 and
           (j>6 or rng.randrange(7)==0) else 0 for k in basis}
        s=[sum(y*y for k,y in z.items() if len(inner.intersection(k))==i) for i in range(3)]
        q=sum(s)
        r=j-5
        R=r*r
        N,D,P,W,*_=calc(dict(z)|{e:r})
        block_check(dict(z)|{e:r},r,s)
        W0=calc(z)[3]
        assert N==R+q
        cross=W-4*R*s[0]-W0
        for t in (-3,-1,0,1,2,4):
            nt,dt,pt,wt,*_=calc(dict(z)|{e:t*r})
            assert nt==t*t*R+q
            assert dt==D-(1-t*t)*R*(4*q+4*s[0]+2*s[1])
            assert wt==W0+cross*t+4*R*s[0]*t*t
            gram=16*W0+4*cross*(t-3)+4*R*s[0]*(t-3)**2
            assert gram>=0
            gap=(7-t)*(D-4*(1-t*t)*R*q)-4*(1+t)*W
            assert 3*gap==(7-t)*(3*dt-4*wt)+(1-t)*gram+6*(7-t)*(1-t*t)*R*s[1]
            count+=1
    print("12 block-variance checks on integer normal data")
    print(count,"independent integer coordinate checks of both polynomials and the defect")


if __name__=='__main__':
    points=list(map(Q,('0','.22','.265','.31','.43')))
    for j in range(4):
        certificate('ten_'+str(j),points[j],points[j+1])
    cloud_old()
    trial(False)
    trial(True)
    controls()
