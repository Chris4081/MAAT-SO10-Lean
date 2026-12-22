from exact import R,certify
import json
from itertools import combinations_with_replacement
weights=json.load(open('weights.json'))
assert len(weights)==54 and all(R(w)>0 for i,j,w in weights)
def test(x):
    t=x+[4-sum(x)]
    v=[a-b for a,b in zip(t,t[1:])]+[R('.7206')-t[0],t[-1]-R('.08'),R('2.5578')-sum(t[:4]),R('2.02')-sum(t[:3]),t[7]+R('1.14')*t[9]-R('.38994'),t[7]+R('2.1')*t[9]-R('.52228'),t[5]+R('1.2')*t[7]+R('1.6')*t[9]-R('.75719')]
    assert sum(a*a for a in t)+sum(R(w)*v[i]*v[j] for i,j,w in weights)==R(118729766990309,57245000000000)<R(56,27)
zero=[0]*9
test(zero)
for i in range(9):
    x=zero.copy(); x[i]+=1;test(x)
    for j in range(i,9):
        y=x.copy(); y[j]+=1;test(y)
print('54 products, unisolvent 55 points OK')
D,l,t,p=map(R,'1.864670 .3293282 .18 1.1457'.split())
A=D-4*l;B=D-3*l-t*t/D;E=D-l-1/B;s=t*t/E
assert min(A,B,E)>0 and 1/A+t*t/B<=D
k=1/(3*p)-s/2
assert k>0 and max(1+3*s/2,p/2+2/(3*p)+s/2+s*s/(4*k))<=D-2*l
L=R('2.5578')
assert R(31,27)+R('.307')**2<R(497,400)
for i,j,t,D,l in [('.307','.36','.18','1.864670','.3293282'),('.36','.49','.22','1.922','.34644'),('.49','.73','.4','2.26','.44424')]:
    t,D,l=map(R,(t,D,l))
    for v in map(R,(i,j)):
        assert (D-l*L-t*v)**2+v*v/2+(4-L)**2/8<R(497,400)
print('support .18 + endpoints OK')
N=lambda x:R('1.7175')-R('.298')*x
assert certify(lambda x:((N(x)-x)*(N(x)-1)-R('.04'))**2-(N(x)-x)**2*x*(1-x),4,R('.5'),R(1))
assert (N(1)-1)**2>R('.04') and (N(1)-R(4,3))*(N(1)-R(20,21))>R('.04')
a,b,t=R(1592,837),R(1867417,10600000),R(151,140)
s=R('.166')*t
assert a>=b and b*R('.212')==t*R('.83')*R('.298')*R('.14')
assert a-b==R(15312171971,8872200000) and 1/b-1/a==R(15312171971,2972927864)
z=(a-b)*R('.022')+R('.0796')/a+R('.0054')/b+t*(R('.83')*N(0)+R('.34'))*R('.14')+R('.254')/t+117*s*s*t*R('.085')/17-s*R('.32')
assert z<R('.57550')
print('linear bound and free cut OK',float(z))
