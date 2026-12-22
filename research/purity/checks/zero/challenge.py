"""Partial scalar obstruction and rejection by the coupled row estimates."""
from certificate import R,floorroot as lo,ceilroot as hi
D,c,b,d,z,H,g,m,y,V=map(R,('.2','.33','.108','.075','.06','.12','.04','.965','.487','.122'))
a=R(2,3)-D/4-3*b/4-d/4-c/2
e=R(1,3)+D/4-b/4-3*d/4-c/2
t2=R(8,9)*D-R(5,12)*D**2
W=m*m+y*y
U=R(3,4)*H**2
k0=lo((2-z+lo(z*(4-3*z)))/2)
assert a+b+c+d+e==1 and 4*a+3*b+2*c+d==R(8,3)-D
assert W>R(31,27) and 2*y*y<=(R(4,3)+D)**2/4 and 12*m*m<=(R(10,3)+D)**2
assert c*V<=abs(c-e)*H+2*lo(c*e)*g
assert lo(U+V*V)+lo(R(19,12))*b+R(3,2)*d>=hi(t2)
assert m<=2*lo(a*e)+min(k0*c,lo(R(4,3)*c*c-H*H))+2*lo((1-z)*b*d)
assert y<=2*lo(c*e-g*g)+d
print('Partial scalar example only: W =',W,'delta =',D,'a,b,c,d,e =',a,b,c,d,e)
# Best case for the odd projections required by these masses.
X=(m-2*hi(a*e)-hi(R(4,3)*c*c-H*H))/2
f=y-2*hi(c*e-g*g)
assert X>0 and f>0
inner=R(3,4)*(b-d)**2+2*(b*d-X*X/(1-z))
outer=hi(R(5,6))*b+hi(R(3,2)*(d*d-f*f))
even=hi(U+((abs(c-e)*H+2*hi(c*e)*g)/c)**2)
assert even+hi(inner+outer**2)<R(31,100)<R(40,100)<lo(t2)
print('Coupled rows force t < 0.31, but t > 0.40. Rejected.')
