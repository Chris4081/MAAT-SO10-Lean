"""Independent arithmetic checks of the ninth condition. Standard library only.

Run with python3 -B tools/check_ninth.py. Tests of fields use integer
coordinates, no floating point diagonalization or approximate comass.
"""
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
import random
import re


def certificate(name, lo, hi):
    """66 monomials in t_1,...,t_10,R, plus the linear term in W."""
    deletion = name.startswith('erased_')
    file = 'ErasedProducts.lean' if deletion else 'NinthProducts.lean'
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
                     dim9=4*D+44*t[-1]*(n-t[-1])-8*W,
                     sharp=3*D-4*W, defect=7*(p-8*R*(n-R))-W)
        if deletion:
            other['dim9'] = D + (4*n+6*t[0]-8*t[9])*t[9] - 2*W
        value = sum(w*(other[k] if isinstance(k,str) else gaps[k[0]]*gaps[k[1]])
                    for w,k in terms)
        assert value == p-(Q(181,100) if deletion else Q(451,250))*n*n
    for i in range(11):
        for j in range(i,11):
            check([int(k in (i,j)) for k in range(11)],0)
    check([0]*11,1)
    print(name,len(terms),'positive terms, 67 exact coefficient checks')


def scalar():
    a,b = Q('0.08355109347883612'),Q('0.14786264428575807')
    p0 = Q('2.104')
    e0 = p0*a - 2*b + Q('0.12')
    assert e0 > Q('0.00006621')
    print('energy at 2.104, C=-2, K=0.03',e0, float(e0))
    example(Q('0.5'),Q('0.5'),[75]*4+[25]*2+[20]+[10]*3,[110]*6+[90]+[46]*3,
            '1.555','1.11',a,b)
    example(Q('0.56'),Q('0.4'),[74]*4+[26]*2+[24]+[10,10,8],[115]*6+[108,52,52,Q('42.64')],
            '1.5904','1.1808',a,b)
    example(Q('0.56'),Q('0.4'),[75]*4+[Q(100,6)]*6,[Q(1000,9)]*4+[Q(2200,27)]*6,
            '19/12','7/6',a,b)


def example(r,z,axes,parts,d0,w0,a,b):
    n,p,c=1,2,-2
    R=r*r
    q=n-R
    t=[Q(x,100) for x in axes]
    w=[Q(x,100) for x in parts]
    D=4-sum(x*x for x in t)
    W=2*D-p
    assert (D,W)==(Q(d0),Q(w0)) and 4*W<=3*D
    assert sum(t)==4 and t==sorted(t,reverse=True) and sum(w)==8*W
    assert sum(t[:3])<=2+R and sum(t[:5])<=3+R
    assert 8*R*q<=p and 5*q<=4*p and 5*(2-4*R)<=4*p
    assert abs(z)<=q and Q(4,5)**2<=q and abs(c)<=3*r*q+Q('5.59')*q*Q(4,5)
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
    energy=a*p+b*c+Q('0.03')*c*c
    assert energy==Q('-0.0086231016138439')
    print('scalar obstruction only',D,W,energy)
    if 4*R<=n and sum(t[:4])>=3*n:
        print('excluded by the separate saturation theorem, C would be zero')
        return
    if w0=='1.1808':
        lower=2*(W-6*t[-1]*(1-t[-1]))
        upper=D-(8-6*t[0])*t[-1]+4*t[-1]**2
        assert lower>upper
        print('spectrum excluded by deletion even with maximal w10',lower,'>',upper)
        return
    assert all(2*(W-y)<=D-(8-6*t[0])*x+4*x*x for x,y in zip(t,w))
    print('survives the deletion tests on all ten axes')
    K=(2*b-2*a)/4
    kappa=288*K/(9-8*K)
    print('thresholds forced by this relaxation witness only', float(K),float(kappa))
    A=Q('1.81')*a
    # Minimize the two quadratics in N exactly after completing the square in C.
    const_min = 3-9/(3+A)-b*b/(4*Q('0.038'))
    pair_min = 3-8*b*b/Q('1.256')-(3+b*b/9)**2/(3+A)
    assert min(const_min,pair_min)>0
    print('strict completion margins',float(const_min),float(pair_min))


axes = tuple(range(10))
basis = list(combinations(axes,4))
pairs = list(combinations(axes,2))
tri = list(combinations(axes,3))
octs = list(combinations(axes,8))
inner = frozenset(range(4))


def parity(a,b):
    return (-1)**sum(i>j for i in a for j in b)


def item(x,a,b):
    if set(a).intersection(b):
        return 0
    return parity(a,b)*x[tuple(sorted(a+b))]


def gram(rows):
    return [[sum(i*j for i,j in zip(u,v)) for v in rows] for u in rows]


def calc(x):
    N = sum(u*u for u in x.values())
    Y = [[item(x,(i,),j) for j in tri] for i in axes]
    T = gram(Y)
    t = [T[i][i] for i in axes]
    D = 4*N*N-sum(s*s for row in T for s in row)
    B = [[item(x,i,j) for j in pairs] for i in pairs]
    BB = gram(B)
    C = sum(u*v for row,line in zip(B,BB) for u,v in zip(row,line))
    P = 6*N*N-sum(u*u for row in BB for u in row)
    core = [k for k,p in enumerate(pairs) if set(p)<=inner]
    z = sum(parity(pairs[i],pairs[j])*BB[i][j]
            for i in core for j in core if not set(pairs[i]).intersection(pairs[j]))
    masses = []
    for I in octs:
        parts=0
        for a in combinations(I,4):
            b=tuple(j for j in I if j not in a)
            parts+=parity(a,b)*x[a]*x[b]
        masses.append(parts**2)
    W = sum(masses)
    w = [sum(v for I,v in zip(octs,masses) if j in I) for j in axes]
    assert sum(t)==4*N and P==2*D-W and 4*W<=3*D and sum(w)==8*W
    f = [v*(N-v) for v in t]
    for i in axes:
        assert 0<=w[i]<=W and w[i]<=6*f[i] and W-w[i]<=(N-t[i])**2
        assert 8*(W-w[i])<=4*(sum(f)-f[i])
        left=2*(W-w[i])
        reduced=[sum(v*v for S,v in x.items() if i not in S and j in S) for j in axes]
        cost=4*(N-t[i])**2-sum(q*q for q in reduced)
        assert left<=cost<=sum(f)-(8*N-6*max(t))*t[i]+4*t[i]**2
    return N,D,P,W,C,z,t,w


def fields():
    # Tight hyperplane test, zero and simple controls.
    for support in [[],[basis[0]],[basis[0],(4,5,6,7)],[(0,1,4,5),(2,3,4,5)]]:
        x={s:int(s in support) for s in basis}
        n,D,p,W,c,z,t,w=calc(x)
        if support==[basis[0],(4,5,6,7)]:
            assert W-w[9]==(n-t[9])**2==4 and W*2==D
            assert W-w[9]>Q(999,1000)*(n-t[9])**2
            print('sharp Hodge control: W-w10 = (N-t10)^2 =',W-w[9])
        if support==[(0,1,4,5),(2,3,4,5)]:
            assert z==2
            print('projection control z =',z,'s2 = 2')
    rng=random.Random(9019)
    for k in range(128):
        # Four support dimensions. Half of the cases have normal-frame structure.
        dim=7+k%4
        x={s:rng.randint(-2,2) if s[-1]<dim else 0 for s in basis}
        if (k//4)%2==0:
            calc(x)
            continue
        r=rng.randint(1,4)
        Z={s:(v if len(inner.intersection(s))<=2 else 0) for s,v in x.items()}
        q,dz,_,wz,cz,z,*_=calc(Z)
        sector=[sum(v*v for s,v in Z.items() if len(inner.intersection(s))==j) for j in range(3)]
        s0,s1,s2=sector
        X=dict(Z)
        X[basis[0]]=r
        n,D,P,W,C,_,t,w=calc(X)
        R=r*r
        assert n==q+R and q==sum(sector) and abs(z)<=s2 and C==cz+3*r*z
        assert D==dz+R*(8*s0+6*s1+4*s2)
        assert 4*W<=80*R*s0+5*wz
        assert 16*W<=15*D+R*(200*q-260*abs(z))
        assert W<=7*(P-8*R*q)
    print('integer fields: 4 controls + 64 general + 64 normal pairs, all tests passed')
    print('seed 9019. Normal support alone does not certify a nearest blade.')


if __name__ == '__main__':
    certificate('nine_low',0,Q('0.29'))
    certificate('nine_mid',Q('0.29'),Q('0.36'))
    certificate('erased_low',0,Q('0.29'))
    certificate('erased_mid',Q('0.29'),Q('0.36'))
    scalar()
    fields()
