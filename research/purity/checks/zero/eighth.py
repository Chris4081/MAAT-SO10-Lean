"""Generate exact elementary square completions for the rescaled occupations."""
from pathlib import Path
import sympy as sp
j,q,x,r,u=sp.symbols('j q x r u')
R=sp.Rational
def show(z):return str(sp.expand(z)).replace('**','^')
def vertex(f,y):
 a=sp.expand(f).coeff(y,2)
 assert a<0
 return sp.expand(-f.diff(y).subs(y,0)/(2*a))
s="""import Cascade
noncomputable section
namespace VZero
open SharedR
set_option maxHeartbeats 12000000
set_option maxRecDepth 8000
"""
for label,scale,alp,k,c in [('Eighth','6.44','.737','1.8','.434')]:
 a,b,K,C=map(R,[scale,alp,k,c]); h=a-1
 N=1+h*j; y=a*q-h*x
 f=(N*N+4*N*y-5*y*y+4*(h+b)*x*(1-j-x)+6*b*j*(1-j))/(a+b)
 vx=vertex(f,x);g=sp.expand(f.subs(x,vx))
 bound=g.subs(q,C-K*j);vj=vertex(bound,j)
 w0=bound.subs(j,vj); assert w0<31/R(27)
 print(label,'margin',float(31/R(27)-w0))
 s+=f"""
def {label} (W j t R : ℝ) : Prop :=
  ∃ q x : ℝ, q ≤ t ∧ R ≤ 4*x*(1-j-x) ∧
    Base (1+{h}*j) ({a}*W-{h}*R) ({a}*q-{h}*x)

theorem {label.lower()}_cut (W j t R : ℝ) (hw : 31/27 ≤ W) (hj : 0.038 ≤ j)
    (floor : W-R ≤ 6*j*(1-j)) (h : {label} W j t R) :
    {C} < t+{K}*j := by
  obtain ⟨q,x,qu,rr,b⟩ := h
  have scaled := base _ _ _ b
  by_contra! h
  have z : 0 ≤ {C}-{K}*j-q := by linarith
  linarith only [hw,rr,scaled,floor,z,mul_nonneg (sub_nonneg.mpr hj) z,
    sq_nonneg ({C}-{K}*j-q),sq_nonneg (x-({show(vx)})),sq_nonneg (j-{vj})]
#print axioms {label.lower()}_cut
"""
Path(__file__).with_name('Eighth.lean').write_text(s+'end VZero\n')
