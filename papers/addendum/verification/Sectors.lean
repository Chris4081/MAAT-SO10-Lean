import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic
noncomputable section
namespace DoubleStep
set_option maxHeartbeats 6200000

-- The two summands in the component of inner degree three.
def Top3 (W L P : ℝ) : Prop :=
  ∃ a b c e p q : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ e ∧
  a+b+c+e=1 ∧ L=3*a+2*b+c ∧ 0 ≤ p ∧ 0 ≤ q ∧
  p^2 ≤ 4*a*e ∧ 3*q^2 ≤ 16*b*c ∧ W ≤ (p+q)^2+P

theorem three (W a b c : ℝ) (hw : 32/25 ≤ W)
    (hu : a ≤ 0.7051) (ab : b ≤ a) (bc : c ≤ b)
    (h : Top3 W (a+b+c) ((1-a)^2+(1-b)^2+(1-c)^2)) :
    a+b+c < 2.001 := by
  by_contra! hL
  obtain ⟨A,B,C,E,p,q,ha,hb,hc,he,tot,deg,hp,hq,pp,qq,bnd⟩ := h
  have p1 : p ≤ (1.785-3*0.40824)*A+1.785*E := by
    by_contra! bad
    linarith only [pp,mul_nonneg ha he,sq_nonneg ((1.785-3*0.40824)*A-1.785*E),
      mul_pos (sub_pos.mpr bad) (show 0 < p+((1.785-3*0.40824)*A+1.785*E) by linarith)]
  have q1 : q ≤ (1.785-2*0.40824)*B+(1.785-0.40824)*C := by
    by_contra! bad
    linarith only [qq,mul_nonneg hb hc,sq_nonneg ((1.785-2*0.40824)*B-(1.785-0.40824)*C),
      mul_pos (sub_pos.mpr bad) (show 0 < q+((1.785-2*0.40824)*B+(1.785-0.40824)*C) by linarith)]
  have cut : p+q ≤ 1.785-0.40824*2.001 := by linarith
  have u := pow_le_pow_left₀ (add_nonneg hp hq) cut 2
  have U : 0 ≤ 0.7051-a := by linarith
  have V : 0 ≤ 0.7051-b := by linarith
  have Z : 0 ≤ 0.7051-c := by linarith
  have w := pow_le_pow_left₀ (add_nonneg (add_nonneg U V) Z)
    (show 0.7051-a+(0.7051-b)+(0.7051-c) ≤ 3*0.7051-2.001 by linarith) 2
  linarith only [hw,bnd,u,w,mul_nonneg U V,mul_nonneg U Z,mul_nonneg V Z,hL]

-- Abel summation against the majorizing spectrum (.7051,.7051,.5908,.585).
theorem four (a b c d : ℝ) (ha : a ≤ 0.7051) (ab : b ≤ a) (bc : c ≤ b) (cd : d ≤ c)
    (three : a+b+c ≤ 2.001) (lo : 2.586 ≤ a+b+c+d) :
    (1-a)^2+(1-b)^2+(1-c)^2+(1-d)^2 ≤ 0.514 := by
  have x := mul_nonneg (show 0 ≤ a+b+c+d-2.586 by linarith) (show 0 ≤ 1-a+0.2949 by linarith)
  have y := mul_nonneg (show 0 ≤ b+c+d-1.8809 by linarith) (show 0 ≤ a-b by linarith)
  have z := mul_nonneg (show 0 ≤ c+d-1.1758 by linarith) (show 0 ≤ b-c+0.1143 by linarith)
  have t := mul_nonneg (show 0 ≤ d-0.585 by linarith) (show 0 ≤ c-d+0.0058 by linarith)
  linarith only [x,y,z,t]

def Top4 (W L P : ℝ) : Prop :=
  ∃ m v : ℝ, 0 ≤ m ∧ 0 ≤ v ∧ v^2 ≤ P ∧ W ≤ m^2 + (v^2+P)/2 ∧ 12*m^2 ≤ (6-L)^2 ∧
    m+0.18*v ≤ 2.0051825-0.3742464*L ∧
    m+0.27*v ≤ 2.1915126-0.4292664*L ∧
    m+0.38*v ≤ 2.4176569-0.493454*L

theorem finish (W L P : ℝ) (hl : 2.586 ≤ L) (hl' : L ≤ 4)
    (hp : P ≤ 0.514) (h : Top4 W L P) : W < 32/25 := by
  obtain ⟨m,v,hm,hv,hvp,w,zero,f,g,k⟩ := h
  by_cases a : v ≤ 0.28
  · linarith only [w,zero,hp,pow_le_pow_left₀ hv a 2,
      pow_le_pow_left₀ (show 0 ≤ 6-L by linarith) (show 6-L ≤ 6-2.586 by linarith) 2]
  by_cases b : v ≤ 0.49
  · have z := pow_le_pow_left₀ hm (show m ≤ 2.0051825-0.3742464*2.586-0.18*v by linarith) 2
    linarith only [w,hp,z,a,b,mul_nonneg (show 0 ≤ v-0.28 by linarith) (sub_nonneg.mpr b)]
  by_cases c : v ≤ 0.55
  · have z := pow_le_pow_left₀ hm (show m ≤ 2.1915126-0.4292664*2.586-0.27*v by linarith) 2
    linarith only [w,hp,z,b,c,mul_nonneg (show 0 ≤ v-0.49 by linarith) (sub_nonneg.mpr c)]
  have d : v ≤ 0.718 := by
    by_contra! big
    linarith only [hvp,hp,big,sq_nonneg (v-0.718)]
  have z := pow_le_pow_left₀ hm (show m ≤ 2.4176569-0.493454*2.586-0.38*v by linarith) 2
  linarith only [w,hp,z,c,d,mul_nonneg (show 0 ≤ v-0.55 by linarith) (sub_nonneg.mpr d)]

#print axioms three
#print axioms four
#print axioms finish
end DoubleStep
