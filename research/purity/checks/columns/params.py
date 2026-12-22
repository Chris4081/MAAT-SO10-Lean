from fractions import Fraction as R
# dimensions, thresholds and tangents fixed before validation
M=R('1.4995')
ell=R('.35')
L=R('.8')
r=ell**2/(M-L)
z=R('.43')
def rats(s):return list(map(R,s.split()))
def rows(case):
    if case==0:
        k=rats('.8995 .8695 .6995 .6995')
        p=rats('.27828 .27828 1.08742 1.08742')
        c=rats('.197403 .197502 .03459 .03459')
        u=R('.04787')
    elif case==1:
        k=rats('.9295 .6995 .6995 .6995')
        p=rats('.25851 .30415 1.09278 1.09278')
        c=rats('.205556 .188374 .034116 .034116')
        u=R('.04775')
    else:
        k=rats('.9 .7 .7 .7')
        p=[R(5,18)]*2+[R(10,9)]*2
        c=rats('.197752 .198581 .032394 .032394')
        u=R('.0472')
    m=M if case!=2 else R('1.50015')
    return [(m,ell**2/(m-L),k[i],p[i],c[i],u) for i in range(4)]
