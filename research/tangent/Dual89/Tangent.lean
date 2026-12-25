import Proj91.Lines

/-! A supporting curve through the even endpoint. -/
noncomputable section
namespace Dual89
open BFProj FourCut Purity16 Fock16
set_option maxHeartbeats 4800000

lemma commonExact {r q g : ℝ} (rp : 0 < r) (rr : r^2 = 12)
    (h : Common q g) : r*q ≤ 4 := by
  obtain ⟨z,k,β,s,t,i,j,hz,hu,rfl,rfl,n,_,_,p,_⟩ := h
  have k : r*((Real.sqrt z+Real.sqrt (4-3*z))/2) ≤ 4 := by
    linarith only [rr,Real.sq_sqrt hz,Real.sq_sqrt (show 0 ≤ 4-3*z by linarith),
      sq_nonneg (Real.sqrt z-r/6),sq_nonneg (Real.sqrt (4-3*z)-r/2)]
  have t1 : Real.sqrt (1-2*z) ≤ 1 := by
    apply le_of_sq_le_sq _ (by norm_num)
    linarith only [Real.sq_sqrt (show 0 ≤ 1-2*z by linarith),hz]
  have b : r*Real.sqrt (1-2*z) ≤ 4 := by
    linarith only [mul_le_mul_of_nonneg_left t1 rp.le,rr,sq_nonneg (r-4)]
  linarith only [mul_le_mul_of_nonneg_left p rp.le,n,
    mul_le_mul_of_nonneg_right k (sq_nonneg s), mul_le_mul_of_nonneg_right b (sq_nonneg t)]

theorem joint {r q g u : ℝ} (rp : 0 < r) (rr : r^2 = 12)
    (h : Common q g) (lo : 0 ≤ u) (hi : u ≤ 0.028) :
    r*q + u*g^2 ≤ 4 + 0.52*u := by
  have k := commonExact rp rr h
  have rl : 3.46410 ≤ r := by
    by_contra! e
    linarith only [rr,pow_le_pow_left₀ rp.le e.le 2]
  have rh : r ≤ 3.464102 := by
    apply le_of_sq_le_sq _ (by norm_num)
    linarith only [rr]
  have at28 : r*q + 0.028*g^2 ≤ 4 + 0.52*0.028 := by
    have cp := mul_le_mul_of_nonneg_left (Proj91.common1 q g h) rp.le
    linarith only [cp,k,rh,mul_le_mul_of_nonneg_right rl (sq_nonneg g)]
  linarith only [mul_le_mul_of_nonneg_left at28 lo,
    mul_le_mul_of_nonneg_left k (sub_nonneg.mpr hi)]

lemma block {a b x A B : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : 0 ≤ A) (hb' : 0 ≤ B)
    (h : x^2 ≤ 4*(A*B)*(a*b)) : x ≤ A*a+B*b := by
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [h,sq_nonneg (A*a-B*b)]

end Dual89
#print axioms Dual89.commonExact
#print axioms Dual89.joint
#print axioms Dual89.block
