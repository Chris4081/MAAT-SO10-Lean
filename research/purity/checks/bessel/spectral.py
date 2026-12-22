"""Reconstruct the scalar spectral certificate exactly from a frozen support."""
from pathlib import Path
import sympy as sp
from itertools import combinations_with_replacement
from textwrap import dedent
import json
if not __debug__: raise RuntimeError("Enable assertions")
root=Path(__file__).resolve().parent
r=sp.Rational
target=r(497,400)
S=r(56,27); D=4-S
top=r('2.5578')
u=r('.7206'); lower=r('.08')
L=['''import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic
noncomputable section
namespace FreshProducts
set_option maxHeartbeats 26000000
set_option maxRecDepth 20000
''']
def rat(z):
    z=r(z)
    return f'({z.p}/{z.q})' if z.q!=1 else f'({z.p})'
P=L.append
support=[(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 11), (1, 6), (1, 8), (1, 9), (1, 11), (2, 6), (2, 8), (2, 9), (2, 12), (2, 13), (3, 6), (3, 9), (3, 11), (3, 12), (3, 13), (4, 6), (4, 7), (4, 8), (4, 9), (4, 11), (4, 12), (4, 13), (4, 15), (5, 6), (5, 7), (5, 8), (5, 9), (5, 11), (5, 12), (5, 13), (5, 15), (6, 8), (6, 9), (6, 10), (6, 15), (7, 8), (7, 9), (7, 11), (7, 14), (8, 9), (8, 10), (8, 11), (10, 13), (10, 15), (11, 11)]
names=list("abcdefghij")
T=sp.symbols("a b c d e f g h i j")
sub={T[-1]:4-sum(T[:-1])}
sq=sum(v**2 for v in T)
slack=[T[i]-T[i+1] for i in range(9)]+[u-T[0],T[-1]-lower,top-sum(T[:4]),r('2.0200')-sum(T[:3]),T[7]+r('1.14')*T[9]-r('.38994'),T[7]+r('2.1')*T[9]-r('.52228'),T[5]+r('1.2')*T[7]+r('1.6')*T[9]-r('.75719')]
mon=[z*y for z,y in combinations_with_replacement(T[:-1],2)]+list(T[:-1])
def vec(e):
    p=sp.Poly(e.subs(sub),*T[:-1])
    return sp.Matrix([p.coeff_monomial(m) for m in mon])
cols=[slack[i]*slack[j] for i,j in support]
A=sp.Matrix.hstack(*map(vec,cols))
co=A.gauss_jordan_solve(-vec(sq))[0]
assert min(co)>0
bound=sp.expand((sq+sum(z*y for z,y in zip(cols,co))).subs(sub))
assert bound.is_Rational and bound<S
print('spectral sum of squares plus 54 positive products =',bound,'margin',S-bound)
def show(z):return str(z).replace('**','^')
P('theorem spectrum ('+' '.join(names)+' : ℝ) (tr : '+'+'.join(names)+' = 4)')
for i,z in enumerate(slack):P(f'    (h{i} : 0 ≤ {show(z)})')
P('    : '+show(sq)+' < 56/27 := by')
P('  have J : j = 4-a-b-c-d-e-f-g-h-i := by linarith only [tr]')
P('  subst j')
for i,j in support:P(f'  have p{i}_{j} := mul_nonneg h{i} h{j}')
P('  have cert : '+show(sq.subs(sub))+' +\n    '+' +\n    '.join(rat(v)+'*('+show(slack[i].subs(sub))+')*('+show(slack[j].subs(sub))+')' for (i,j),v in zip(support,co))+' = '+rat(bound)+' := by ring')
P('  linarith only [cert,'+','.join(f'p{i}_{j}' for i,j in support)+']')
assert len(co)==54
P('#print axioms spectrum\nend FreshProducts')
(root/'FreshProducts.lean').write_text('\n'.join(L)+'\n')
(root/'weights.json').write_text(json.dumps([(i,j,str(w)) for (i,j),w in zip(support,co)],indent=2))
