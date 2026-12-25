import Dual89.Curve

/-! Convex interpolation on the four remaining strips (adapted from Proj91.Close). -/
noncomputable section
namespace Dual89
open Proj91
open BFProj FourCut Purity16 Fock16
set_option maxHeartbeats 4400000

def excess (D l τ L v : ℝ) :=
  (D-l*L-τ*v)^2 + 0.501*v^2 - (6-L)^2/12

lemma vertical {D l τ L v : ℝ}
    (low : 2.584 ≤ L) (high : L ≤ 8/3) (c : 1/12 ≤ l^2)
    (a : excess D l τ 2.584 v ≤ 0)
    (b : excess D l τ (8/3) v ≤ 0) :
    excess D l τ L v ≤ 0 := by
  unfold excess at *
  linarith only [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr high),
    mul_le_mul_of_nonneg_left b (sub_nonneg.mpr low),
    mul_nonneg (sub_nonneg.mpr c) (mul_nonneg (sub_nonneg.mpr low) (sub_nonneg.mpr high))]

lemma horizontal {D l τ L v a b : ℝ}
    (ab : a < b) (va : a ≤ v) (vb : v ≤ b)
    (p : excess D l τ L a ≤ 0)
    (q : excess D l τ L b ≤ 0) :
    excess D l τ L v ≤ 0 := by
  unfold excess at *
  apply le_of_mul_le_mul_left _ (sub_pos.mpr ab)
  linarith only [mul_le_mul_of_nonneg_left p (sub_nonneg.mpr vb),
    mul_le_mul_of_nonneg_left q (sub_nonneg.mpr va),
    mul_nonneg (mul_nonneg (sub_nonneg.mpr ab.le) (show 0 ≤ τ^2+0.501 by positivity))
      (mul_nonneg (sub_nonneg.mpr va) (sub_nonneg.mpr vb))]

lemma strip {D l τ L v m x a b : ℝ}
    (m0 : 0 ≤ m) (low : 2.584 ≤ L) (high : L ≤ 8/3) (lo : L ≤ x)
    (line : m+τ*v ≤ D-l*x) (va : a ≤ v) (vb : v ≤ b)
    (ab : a < b) (lp : 0 ≤ l) (c : 1/12 ≤ l^2)
    (p : excess D l τ 2.584 a ≤ 0)
    (q : excess D l τ (8/3) a ≤ 0)
    (r : excess D l τ 2.584 b ≤ 0)
    (s : excess D l τ (8/3) b ≤ 0) :
    m^2+0.501*v^2 ≤ (6-L)^2/12 + 0 := by
  have pm : m ≤ D-l*L-τ*v := by linarith only [line,mul_le_mul_of_nonneg_left lo lp]
  have h := horizontal ab va vb (vertical low high c p q) (vertical low high c r s)
  unfold excess at h
  linarith only [h, pow_le_pow_left₀ m0 pm 2]

theorem projected (m v L : ℝ) (low : 2.584 ≤ L) (high : L ≤ 8/3)
    (m0 : 0 ≤ m) (v0 : 0 ≤ v) (vb : v ≤ 0.71)
    (d : Data m v L) :
    m^2+0.501*v^2 ≤ (6-L)^2/12 + 0 := by
  rcases le_or_gt v 0.085 with h0|h0
  · linarith only [near d m0 v0 h0 low high,sq_nonneg v]
  rcases le_or_gt v 0.123 with h2|h2
  · apply strip m0 low high le_rfl (line1 m v L d) h0.le h2 <;> norm_num [excess]
  rcases le_or_gt v 0.22 with h3|h3
  · apply strip m0 low high le_rfl (line2 m v L d) h2.le h3 <;> norm_num [excess]
  rcases le_or_gt v 0.41 with h4|h4
  · apply strip m0 low high le_rfl (line3 m v L d) h3.le h4 <;> norm_num [excess]
  apply strip m0 low high le_rfl (line4 m v L d) h4.le vb <;> norm_num [excess]


end Dual89
#print axioms Dual89.strip
#print axioms Dual89.projected
