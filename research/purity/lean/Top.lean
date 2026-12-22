import Finish
import Balance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic
noncomputable section
namespace SharedR
set_option maxHeartbeats 6200000

-- The two summands in the component of inner degree three.
def Top3 (W L P : ℝ) : Prop :=
  ∃ a b c e p q : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ e ∧
  a+b+c+e=1 ∧ L=3*a+2*b+c ∧ 0 ≤ p ∧ 0 ≤ q ∧
  p^2 ≤ 4*a*e ∧ 3*q^2 ≤ 16*b*c ∧ W ≤ (p+q)^2+P

theorem three (W a b c : ℝ) (hw : 251/200 ≤ W)
    (hu : a ≤ 0.71545) (ab : b ≤ a) (bc : c ≤ b)
    (h : Top3 W (a+b+c) ((3-(a+b+c))^2/3)) :
    a+b+c < 2.0113 := by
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
  have cut : p+q ≤ 1.785-0.40824*2.0113 := by linarith
  have u := pow_le_pow_left₀ (add_nonneg hp hq) cut 2

  have qv := pow_le_pow_left₀ (show 0 ≤ 3-(a+b+c) by linarith)
    (show 3-(a+b+c) ≤ 3-2.0113 by linarith only [hL]) 2
  linarith only [hw,bnd,u,qv]
#print axioms three
end SharedR
