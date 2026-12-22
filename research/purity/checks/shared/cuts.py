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
namespace SharedCap
open SharedR
set_option maxHeartbeats 12000000
set_option maxRecDepth 8000
"""
for label,scale,alp,k,c in [('First','3.38','.313','1.14','.39016'),('Second','5.57','.63','2.1','.52263')]:
 a,b,K,C=map(R,[scale,alp,k,c]); h=a-1
 N=1+h*j; y=a*q-h*x
 f=(N*N+4*N*y-5*y*y+4*(h+b)*x*(1-j-x)+6*b*j*(1-j))/(a+b)
 vx=vertex(f,x);g=sp.expand(f.subs(x,vx))
 bound=g.subs(q,C-K*j);vj=vertex(bound,j)
 w0=bound.subs(j,vj); assert w0<R(1243,1000)
 print(label,'margin',float(R(1243,1000)-w0))
 s+=f"""
def {label} (W j t R : ℝ) : Prop :=
  ∃ q x : ℝ, q ≤ t ∧ R ≤ 4*x*(1-j-x) ∧
    Base (1+{h}*j) ({a}*W-{h}*R) ({a}*q-{h}*x)

theorem {label.lower()}_cut (W j t R : ℝ) (hw : 1.243 ≤ W) (hj : 0.08 ≤ j)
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
a,b,d=map(R,['2.44','1.04','2.07']);h=a-1;H=d-1
N=1+h*j;B=a*r-h*x;V=a*u-h*x
g=(R(9,5)*(N+H*B)**2+H*(N-B)**2-20/(4+5*H)*(d*V-(R(2,5)+H/2)*N+H*B/10)**2)/d
f=(g+4*(h+b)*x*(1-j-x)+6*b*j*(1-j))/(a+b)
vx=vertex(f,x);Q=sp.expand(f.subs(x,vx))
e=(R('.75769')-R('1.6')*j)/R('2.2')
end=R('.75769')-R('2.8')*j
mid=(R('.75769')-R('1.6')*j-u)/R('1.2')
eq=Q.subs(r,e).expand()
left=eq.subs(u,e).expand()
line=Q.subs(r,mid).expand()
right=line.subs(u,end).expand()
slope=sp.cancel((right-left)/(end-e))
assert line.coeff(u,2)>0 and eq.coeff(u,2)<0
jl=vertex(left,j);jr=vertex(right,j)
for label,F,z in [('edge',left,jl),('end',right,jr)]:
 print(label,'margin',float(R(1243,1000)-F.subs(j,z)))
 assert F.subs(j,z)<R(1243,1000)
s+=f"""
-- b = smallest occupation after the first scaling.
-- v is the adjusted Rayleigh upper witness in the second scaling.
def Again (N W b v : ℝ) : Prop :=
  0 ≤ b ∧ 2*v ≤ N ∧ ∃ x R : ℝ,
  R ≤ 4*x*(N-b-x) ∧ Base (N+1.07*b) (2.07*W-1.07*R) (2.07*v-1.07*x)

def G (N b v : ℝ) : ℝ :=
  (9/5*(N+1.07*b)^2+1.07*(N-b)^2-20*100/935*(2.07*v-0.935*N+0.107*b)^2)*100/207

theorem again (N W b v : ℝ) (h : Again N W b v) : W ≤ G N b v := by
  obtain ⟨_,_,x,R,z,p⟩ := h
  unfold G
  linarith only [base _ _ _ p,z,sq_nonneg (x-(5*2.07*v-2*2.07*b)*100/935)]

theorem grow (N b c v : ℝ) (h : 0 ≤ N) (hb : 0 ≤ b) (hv : 2*v ≤ N)
    (lo : b ≤ c) : G N b v ≤ G N c v := by
  unfold G
  have p := sub_nonneg.mpr lo
  linarith only [mul_nonneg p hb,mul_nonneg p h,mul_nonneg p (sub_nonneg.mpr hv),sq_nonneg (c-b)]

def Nested (W j t z R : ℝ) : Prop :=
  ∃ r u x : ℝ, r ≤ t ∧ u ≤ z ∧ R ≤ 4*x*(1-j-x) ∧
    Again (1+1.44*j) (2.44*W-1.44*R) (2.44*r-1.44*x) (2.44*u-1.44*x)

def Q (j r u : ℝ) : ℝ := {show(Q)}

theorem major (W j r u x R : ℝ) (hj : 0.08 ≤ j) (floor : W-R ≤ 6*j*(1-j))
    (rr : R ≤ 4*x*(1-j-x))
    (a : Again (1+1.44*j) (2.44*W-1.44*R) (2.44*r-1.44*x) (2.44*u-1.44*x))
    (z : ℝ) (hz : r ≤ z) : W ≤ Q j z u := by
  have p := (again _ _ _ _ a).trans (grow _ _ (2.44*z-1.44*x) _
    (by linarith only [hj]) a.1 a.2.1 (by linarith only [hz]))
  unfold G at p
  unfold Q
  linarith only [floor,rr,p,sq_nonneg (x-({show(vx).replace('r','z')}))]

theorem nested_cut (W j t z R : ℝ) (hw : 1.243 ≤ W) (hj : 0.08 ≤ j)
    (jt : j ≤ t) (tz : t ≤ z) (floor : W-R ≤ 6*j*(1-j)) (h : Nested W j t z R) :
    0.75769 < z+1.2*t+1.6*j := by
  obtain ⟨r,u,x,rt,uz,rr,a⟩ := h
  have m := major W j r u x R hj floor rr a
  by_contra! bad
  let e : ℝ := (0.75769-1.6*j)*5/11
  let f : ℝ := 0.75769-2.8*j
  have E : Q j e e < 1.243 := by
    unfold Q e
    linarith only [sq_nonneg (j-{jl})]
  have F : Q j j f < 1.243 := by
    unfold Q f
    linarith only [sq_nonneg (j-{jr})]
  by_cases small : u ≤ e
  · have t1 := m e (by unfold e; linarith only [bad,rt,tz])
    have step : Q j e u ≤ Q j e e := by
      have n := sub_nonneg.mpr small
      have p := mul_nonneg n (sub_nonneg.mpr hj)
      have v := sq_nonneg (e-u)
      unfold Q
      unfold e at *
      linarith only [n,p,v]
    exact (not_lt.mpr hw) ((t1.trans step).trans_lt E)
  have l := sub_nonneg.mpr (le_of_not_ge small)
  have h : 0 ≤ f-u := by unfold f; linarith only [bad,uz,jt]
  have w := mul_nonneg l h
  let y : ℝ := (0.75769-1.6*j-u)*5/6
  have t2 := m y (by unfold y; linarith only [bad,rt,uz])
  let D : ℝ := {show(slope)}
  by_cases pos : 0 ≤ D
  · have step : Q j y u ≤ Q j j f := by
      have p := mul_nonneg h pos
      unfold Q y f
      unfold e f D at *
      linarith only [p,w]
    exact (not_lt.mpr hw) ((t2.trans step).trans_lt F)
  · have step : Q j y u ≤ Q j e e := by
      have p := mul_nonneg l (neg_nonneg.mpr (le_of_not_ge pos))
      unfold Q y e
      unfold e f D at *
      linarith only [p,w]
    exact (not_lt.mpr hw) ((t2.trans step).trans_lt E)

#print axioms again
#print axioms grow
#print axioms major
#print axioms nested_cut
end SharedCap
"""
Path(__file__).with_name('Cuts.lean').write_text(s)
