"""Recheck both spectral certificates and the scalar witnesses with rational arithmetic.

Optional argument: path to shape.csv in the supplied MAAT_Seventh archive.
Usage from the project root: python3 tools/check_seven.py [shape.csv]
"""
import csv
from fractions import Fraction as Q
import hashlib
from pathlib import Path
import re
import sys


def spectral(name, cutoff, bound):
    """Check all 55 coefficients by evaluating at vectors e_i and e_i + e_j."""
    src = (Path(__file__).resolve().parents[1] / "MAATSO10/SpectralProducts.lean").read_text()
    block = src.split("theorem " + name + " ", 1)[1].split("linear_combination", 1)[1].split("\n\n", 1)[0]
    matches = re.findall(r"(?:(?:\(([0-9/]+)\)) \* )?\(mul_nonneg (h\d+|lo) (h\d+|lo)\)", block)
    assert len(matches) == block.count("mul_nonneg")
    def index(s):
        return 9 if s == "lo" else int(s[1:])
    weights = [(Q(c or "1"), index(i), index(j)) for c, i, j in matches]
    assert all(c > 0 for c, i, j in weights)
    for i in range(10):
        for j in range(i, 10):
            # For i=j use e_i. For i<j recover the mixed term via polarization.
            v = [Q(int(k in (i, j))) for k in range(10)]
            n = sum(v)/4
            gaps = [v[k]-v[k+1] for k in range(9)]
            gaps += [v[9], n-v[0], (2+cutoff)*n-sum(v[:3]), (3+cutoff)*n-sum(v[:5])]
            lhs = (4-bound)*n*n - sum(x*x for x in v)
            assert lhs == sum(c*gaps[u]*gaps[w] for c,u,w in weights)
    print(name, len(weights), "positive products, all 55 coefficients exact")


def scalar():
    a,b = Q("0.08355109347883612"), Q("0.14786264428575807")
    r,q,c,p = Q(3,5),Q(16,25),Q(2),Q(2)
    def gap(z):
        return (c-3*r*z)**2+q*z*z-Q(680,77)*q*(p-Q(20,3)*r*r*q-Q(4,3)*r*r*z)
    z0 = Q(21594,37345)
    # Both sides have degree at most two.
    for y in [0,1,-1]:
        assert gap(y) == Q(97,25)*(y-z0)**2 + Q(28834112,359445625)
    print("first tuple: minimum of normalized seventh gap",gap(z0))
    r,q,z = Q(9,20),Q(319,400),Q(3,4)
    floor = Q(55,32)
    joint = Q(11,8)+4*r*r*(3*z-2*q)
    assert joint == Q(38111,20000)
    assert floor-Q(17,10) == Q(3,160)
    assert r*r+q == 1 and 4*r*r <= 1 and 0 <= z <= q and Q(4,5)**2 <= q
    print("second tuple: spectral bound",floor,"joint bound",joint)
    for p in (Q(17,10), Q(9,5), Q(2)):
        assert 5*q <= 4*p and 8*r*r*q <= p
        assert c <= 3*r*q + Q("5.59")*Q(4,5)*q
        assert 7*max(0,c-3*r*q)**2 <= 85*q*(p-8*r*r*q)
        assert 5*(2-4*r*r) <= 4*p and gap(z) <= 0
        assert p+Q("0.30")*c*c < Q("1.77")*c
        energy = a*p-b*c+Q("0.03")*c*c
        assert energy < 0
        print("P",p,"seven yes, eighth",p>=floor,"joint",p>=joint,"energy",energy)


def csv_summary(path):
    digest=hashlib.sha256(path.read_bytes()).hexdigest()
    with path.open(newline="") as stream:
        rows=list(csv.reader(stream))
    assert rows[0] == ["# i","objective","c","p","success"]
    data=[tuple(map(Q,row)) for row in rows[1:]]
    assert all(i==j and s in (0,1) for j,(i,v,c,p,s) in enumerate(data))
    scores=[p+Q("0.30")*c*c-Q("1.77")*abs(c) for _,v,c,p,s in data]
    errors=[abs(v-p-Q("0.30")*c*c-Q("1.77")*c) for _,v,c,p,s in data]
    ok=sum(s for _,v,c,p,s in data)
    print("CSV SHA-256",digest)
    print("rows, successes, flags",len(data),ok,len(data)-ok)
    print("minimum with abs(c), count below -1e-9",float(min(scores)),sum(t < Q(-1,10**9) for t in scores))
    print("largest difference vs signed objective",float(max(errors)))
    print("endpoints within 1e-7 of zero",sum(abs(t) <= Q(1,10**7) for t in scores))


if __name__ == "__main__":
    spectral("spectral_quarter",Q(1,4),Q(11,8))
    spectral("spectral_three_tenths",Q(3,10),Q(33,25))
    scalar()
    if len(sys.argv)>1:
        csv_summary(Path(sys.argv[1]))
