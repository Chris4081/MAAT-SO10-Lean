import Top
import Finish
import Balance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic
noncomputable section
namespace PositiveCap
open SharedR
set_option maxHeartbeats 6200000

theorem three (W a b c : ℝ) (hw : 56/45 ≤ W)
    (hu : a ≤ 0.71981) (ab : b ≤ a) (bc : c ≤ b)
    (h : Top3 W (a+b+c) ((3-(a+b+c))^2/3)) :
    a+b+c < 2.0186 := by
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
  have cut : p+q ≤ 1.785-0.40824*2.0186 := by linarith
  have u := pow_le_pow_left₀ (add_nonneg hp hq) cut 2

  have qv := pow_le_pow_left₀ (show 0 ≤ 3-(a+b+c) by linarith)
    (show 3-(a+b+c) ≤ 3-2.0186 by linarith only [hL]) 2
  linarith only [hw,bnd,u,qv]
#print axioms three
end PositiveCap
