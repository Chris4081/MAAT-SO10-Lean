"""Reproduce the exact counterexamples for the scalar constraints only."""
from fractions import Fraction as Q
from decimal import Decimal, localcontext

a, b = Q("0.08355109347883612"), Q("0.14786264428575807")


def check(r, d, p, c, k, *, heavy=False, sixth=True, upper=0):
    n = r*r + d*d
    if p is None:
        p = 5*n*(2*n-4*r*r)/4
    K = 9*k/(8*(36+k*n)) if heavy else k
    margins = (
        4*p - 5*n*d*d,
        p - 8*r*r*d*d,
        3*r*d*d + Q("5.59")*d**3 - abs(c),
        85*d*d*(p-8*r*r*d*d) - 7*max(0, abs(c)-3*r*d*d)**2,
        4*p - 5*n*(2*n-4*r*r),
    )
    assert min(r,d,p)>0 and min(margins[:-1])>=0
    assert (margins[-1]>=0)==sixth
    energy = 3*(n-1)**2+a*p+b*c+K*c**2
    assert energy < upper
    with localcontext() as ctx:
        ctx.prec = 22
        val = Decimal(energy.numerator)/Decimal(energy.denominator)
        print("kappa" if heavy else "K",k,"sixth",sixth,"energy",val)


check(Q(7,25),Q(24,25),Q(6,5),Q(-3,2),Q(1,20),sixth=False)
check(Q(3,5),Q(4,5),Q(2),Q(-2),Q(3,100))
check(Q("0.46124363"),Q("0.86723438"),None,Q("-1.47786401"),Q("1.62234"),
      heavy=True,upper=Q("-0.00000029"))
check(Q("0.4610512"),Q("0.86691495"),None,Q("-1.47771462"),Q("0.048586"),
      upper=Q("-0.00000108"))
print("All comparisons use exact fractions. Only printed energies are rounded.")
