import Dual89.Summary

/- Exact rational corners. On the thinner interval near the reference,
   a larger coefficient for the odd projection is available. -/
noncomputable section
namespace Orbit89
open BFProj FourCut Proj91 Purity16 Fock16
set_option maxHeartbeats 4800000

theorem smallV {m v L : ℝ} (d : Data m v L) (m0 : 0 ≤ m)
    (v0 : 0 ≤ v) (vb : v ≤ 0.08) (lo : 2.59 ≤ L) (hi : L ≤ 8/3) :
    m^2+0.508*v^2 ≤ (6-L)^2/12 := by
  have rr := Real.sq_sqrt (show (0:ℝ) ≤ 12 by norm_num)
  have vs := pow_le_pow_left₀ v0 vb 2
  have w := Dual89.curve (Real.sqrt_pos.mpr (by norm_num)) rr d
    (show 0 ≤ 1.8*v by positivity) (by linarith only [vs])
  have k : Real.sqrt 12*m ≤ 6-L-0.918*v^2 := by
    linarith only [w,mul_le_mul_of_nonneg_right lo (sq_nonneg v),sq_nonneg v]
  have f := pow_le_pow_left₀ (by positivity) k 2
  rw [mul_pow,rr] at f
  linarith only [f,mul_le_mul_of_nonneg_right hi (sq_nonneg v),
    mul_le_mul_of_nonneg_left vs (sq_nonneg v),sq_nonneg v]

def cornerCost (D l τ L v : ℝ) :=
  (D-l*L-τ*v)^2 + 0.508*v^2 - (6-L)^2/12

lemma vertical {D l τ L v : ℝ}
    (low : 2.59 ≤ L) (high : L ≤ 8/3) (c : 1/12 ≤ l^2)
    (a : cornerCost D l τ 2.59 v ≤ 0)
    (b : cornerCost D l τ (8/3) v ≤ 0) :
    cornerCost D l τ L v ≤ 0 := by
  unfold cornerCost at *
  linarith only [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr high),
    mul_le_mul_of_nonneg_left b (sub_nonneg.mpr low),
    mul_nonneg (sub_nonneg.mpr c) (mul_nonneg (sub_nonneg.mpr low) (sub_nonneg.mpr high))]

lemma horizontal {D l τ L v a b : ℝ}
    (ab : a < b) (va : a ≤ v) (vb : v ≤ b)
    (p : cornerCost D l τ L a ≤ 0)
    (q : cornerCost D l τ L b ≤ 0) :
    cornerCost D l τ L v ≤ 0 := by
  unfold cornerCost at *
  apply le_of_mul_le_mul_left _ (sub_pos.mpr ab)
  linarith only [mul_le_mul_of_nonneg_left p (sub_nonneg.mpr vb),
    mul_le_mul_of_nonneg_left q (sub_nonneg.mpr va),
    mul_nonneg (mul_nonneg (sub_nonneg.mpr ab.le) (show 0 ≤ τ^2+0.508 by positivity))
      (mul_nonneg (sub_nonneg.mpr va) (sub_nonneg.mpr vb))]

lemma strip {D l τ L v m x a b : ℝ}
    (m0 : 0 ≤ m) (low : 2.59 ≤ L) (high : L ≤ 8/3) (lo : L ≤ x)
    (line : m+τ*v ≤ D-l*x) (va : a ≤ v) (vb : v ≤ b)
    (ab : a < b) (lp : 0 ≤ l) (c : 1/12 ≤ l^2)
    (p : cornerCost D l τ 2.59 a ≤ 0)
    (q : cornerCost D l τ (8/3) a ≤ 0)
    (r : cornerCost D l τ 2.59 b ≤ 0)
    (s : cornerCost D l τ (8/3) b ≤ 0) :
    m^2+0.508*v^2 ≤ (6-L)^2/12 + 0 := by
  have pm : m ≤ D-l*L-τ*v := by linarith only [line,mul_le_mul_of_nonneg_left lo lp]
  have h := horizontal ab va vb (vertical low high c p q) (vertical low high c r s)
  unfold cornerCost at h
  linarith only [h, pow_le_pow_left₀ m0 pm 2]

theorem joint508 (m v L : ℝ) (low : 2.59 ≤ L) (high : L ≤ 8/3)
    (m0 : 0 ≤ m) (v0 : 0 ≤ v) (vb : v ≤ 0.706)
    (d : Data m v L) :
    m^2+0.508*v^2 ≤ (6-L)^2/12 + 0 := by
  rcases le_or_gt v 0.08 with h0|h0
  · linarith only [smallV d m0 v0 h0 low high,sq_nonneg v]
  rcases le_or_gt v 0.1218 with h2|h2
  · apply strip m0 low high le_rfl (line1 m v L d) h0.le h2 <;> norm_num [cornerCost]
  rcases le_or_gt v 0.218 with h3|h3
  · apply strip m0 low high le_rfl (line2 m v L d) h2.le h3 <;> norm_num [cornerCost]
  rcases le_or_gt v 0.414 with h4|h4
  · apply strip m0 low high le_rfl (line3 m v L d) h3.le h4 <;> norm_num [cornerCost]
  apply strip m0 low high le_rfl (line4 m v L d) h4.le vb <;> norm_num [cornerCost]



end Orbit89
#check Orbit89.smallV
#print axioms Orbit89.smallV
#check Orbit89.vertical
#print axioms Orbit89.vertical
#check Orbit89.horizontal
#print axioms Orbit89.horizontal
#check Orbit89.strip
#print axioms Orbit89.strip
#check Orbit89.joint508
#print axioms Orbit89.joint508
