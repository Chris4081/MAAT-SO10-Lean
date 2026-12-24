"""Exact control for the all-state coverage question. No optimization or floats."""
from fractions import Fraction as Q
from itertools import combinations
from collections import defaultdict
if not __debug__:
    raise SystemExit("Run without -O")

# Increasing labels in zero-based notation. Positive amplitudes sqrt(weight).
w = {(0,1,2,3):Q(4,9), (0,4,5,6):Q(3,9), (0,7,8,9):Q(2,9)}
assert sum(w.values()) == 1
assert all(len(set(a) & set(b)) == 1 for a,b in combinations(w,2))

def marginal(k):
    # k=1,2. A repeated complement across blades could generate
    # off-diagonal entries. Rule it out explicitly for this example.
    seen = set()
    diag = defaultdict(Q)
    for blade, weight in w.items():
        choices = list(combinations(blade, k))
        for s in choices:
            tail = tuple(i for i in blade if i not in s)
            assert tail not in seen
            seen.add(tail)
            diag[s] += weight/len(choices)
    assert sum(diag.values()) == 1
    return diag

d1,d2 = marginal(1),marginal(2)
p1,p2 = [sum(a*a for a in d.values()) for d in (d1,d2)]
occ = sorted([4*a for a in d1.values()], reverse=True)
assert (p1,p2) == (Q(7,54), Q(58,972))
assert sum(occ)==4 and occ[0]==1 and occ[1]==Q(4,9)
# For any rank-four orthogonal projector, diagonal entries lie in [0,1]
# and sum to four. At most one unit can receive the exceptional weight 1.
upper = 4*occ[1] + (occ[0]-occ[1])
assert upper == sum(occ[:4]) == Q(7,3)
box = list(map(Q, ['.33469','.16944','.27149','.12634','.09824']))
lower = 4 - sum(k*t for k,t in enumerate(box))
assert lower==Q(25156,10000) and lower>upper
print("p1 =",p1,"972*p2 =",972*p2)
print("occupations:", *occ)
print("Any cut <=",upper,"vs. box >=",lower,"gap",lower-upper)
print("PASS: this state cannot meet the mass box in any orbital frame.")
