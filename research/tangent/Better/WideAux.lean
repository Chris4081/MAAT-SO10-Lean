import Orbit89.Stability

/- Width estimates for the odd projection. Intersect the earlier cost
   with two support lines to exclude v at or above 0.08. Below that
   value we retain the linear spectral loss in the curve at t = 2v. -/
noncomputable section
namespace Better
open Orbit89 Purity16 Fock16 DeletionFock16 FourCut
set_option maxHeartbeats 6000000

theorem wide (x : Paper16.Input) (n : ∑ i, ‖x i‖^2 = 1) (p : Paper16.P₁ x = 7/54)
    (small : budget x ≤ 0.010) : 2.653 ≤ Attack91.L₄ x := by
  obtain ⟨eq,hi⟩ := Dual89.variance x n p
  have a : 2.644 ≤ Attack91.L₄ x := by
    linarith only [control x n p,eq,small]
  have sq := mul_le_mul_of_nonneg_right (sub_le_sub_left a (8/3)) (sub_nonneg.mpr hi)
  unfold budget at small
  linarith only [Dual89.score_bound x n p,sq,eq,small]

theorem wide_projection {m v L : ℝ} (data : BFProj.Data m v L)
    (m0 : 0 ≤ m) (v0 : 0 ≤ v) (vb : v ≤ 0.706) (hi : L ≤ 8/3) (lo : 2.653 ≤ L)
    (near : (6-L)^2/12 ≤ m^2+v^2/2 + 0.000371) : v ≤ 0.08 := by
  have j := joint508 m v L (by linarith only [lo]) hi m0 v0 vb data
  have cap : v ≤ 0.218 := by
    apply le_of_sq_le_sq _ (by norm_num)
    linarith only [near,j]
  have sq := mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr lo)
  have dv := mul_nonneg (sub_nonneg.mpr hi) v0
  by_contra! vx
  rcases le_or_gt v 0.11 with s|s
  · have l : m ≤ 1.74351-0.292234*L-0.05*v := by linarith only [Proj91.line1 m v L data]
    have sv := mul_nonneg (sub_nonneg.mpr vx.le) (sub_nonneg.mpr s)
    linarith only [sq,dv,sv,lo,hi,vx,s,near,pow_le_pow_left₀ m0 l 2]
  · have l : m ≤ 1.76812-0.299871*L-0.09*v := by linarith only [Proj91.line2 m v L data]
    have sv := mul_nonneg (sub_nonneg.mpr s.le) (sub_nonneg.mpr cap)
    linarith only [sq,dv,sv,lo,hi,s,cap,near,pow_le_pow_left₀ m0 l 2]

theorem wide_curve {m v L : ℝ} (data : BFProj.Data m v L)
    (m0 : 0 ≤ m) (v0 : 0 ≤ v) (vb : v ≤ 0.08) (hi : L ≤ 8/3) (lo : 2.653 ≤ L) :
    m^2 + 0.577*v^2 ≤ (6-L)^2/12 + 0.0062*(8/3-L) := by
  have rr := Real.sq_sqrt (show (0:ℝ) ≤ 12 by norm_num)
  have vs := pow_le_pow_left₀ v0 vb 2
  have w := Dual89.curve (Real.sqrt_pos.mpr (by norm_num)) rr data
    (show 0 ≤ 2*v by positivity) (by linarith only [vs])
  have k : Real.sqrt 12*m ≤ 6-L-1.04*v^2+0.011*(8/3-L) := by
    linarith only [w,mul_le_mul_of_nonneg_left vs (sub_nonneg.mpr hi),hi]
  have f := pow_le_pow_left₀ (by positivity) k 2
  rw [mul_pow,rr] at f
  linarith only [f,mul_le_mul_of_nonneg_right hi (sq_nonneg v),
    mul_le_mul_of_nonneg_left vs (sq_nonneg v),sq_nonneg v,
    mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr lo),hi]

end Better
#check Better.wide
#print axioms Better.wide
#check Better.wide_projection
#print axioms Better.wide_projection
#check Better.wide_curve
#print axioms Better.wide_curve
