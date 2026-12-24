import PairAxis.Mass
import Mathlib.Tactic
/-! Scalar two-coordinate compression. The leading part is the
equal-weight sum and the remainder is its orthogonal complement. -/
noncomputable section
namespace PairAxis
set_option maxHeartbeats 3600000

theorem combine (k β a b i j C D c d K Z : ℝ)
    (hk : 0 ≤ k) (hb : 0 ≤ β) (ha : 0 ≤ a) (hb' : 0 ≤ b) (hi : 0 ≤ i) (hj : 0 ≤ j)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hd : 0 ≤ d)
    (cap : i+j ≤ 1) (tot : i^2+j^2+D^2 ≤ 3/2) (mass : a^2+b^2+C^2=c)
    (kc : K ≤ 2*k*a*b+β*C^2) (zc : Z^2 ≤ 4*d*(a*j+b*i+C*D)^2) :
    ∃ q g s t I J : ℝ, s^2+t^2=1 ∧ I^2 ≤ 1/2 ∧ I^2+J^2 ≤ 3/2 ∧
      q ≤ k*s^2+β*t^2 ∧ g^2 ≤ (I*s+J*t)^2 ∧ K ≤ q*c ∧ Z^2 ≤ 4*c*d*g^2 := by
  let X := Real.sqrt ((a+b)^2/2)
  let Y := Real.sqrt ((a-b)^2/2+C^2)
  let I := Real.sqrt ((i+j)^2/2)
  let J := Real.sqrt ((i-j)^2/2+D^2)
  have x : X^2 = (a+b)^2/2 := Real.sq_sqrt (by positivity)
  have y : Y^2 = (a-b)^2/2+C^2 := Real.sq_sqrt (by positivity)
  have u : I^2 = (i+j)^2/2 := Real.sq_sqrt (by positivity)
  have v : J^2 = (i-j)^2/2+D^2 := Real.sq_sqrt (by positivity)
  have ub : I^2 ≤ 1/2 := by
    linarith only [u,pow_le_pow_left₀ (add_nonneg hi hj) cap 2]
  have uv : I^2+J^2 ≤ 3/2 := by linarith only [u,v,tot]
  have xy : X^2+Y^2=c := by linarith only [x,y,mass]
  have kb : K ≤ k*X^2+β*Y^2 := by
    rw [x,y]
    linarith only [kc,mul_nonneg hk (sq_nonneg (a-b)), mul_nonneg hb (sq_nonneg (a-b))]
  have z : a*j+b*i+C*D ≤ I*X + J*Y := by
    have e : (i+j)*(a+b)/2 ≤ I*X := by
      apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      rw [mul_pow,u,x];exact le_of_eq (by ring)
    have f : (j-i)*(a-b)/2+C*D ≤ J*Y := by
      apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      rw [mul_pow,v,y]
      linarith only [sq_nonneg ((j-i)*C-(a-b)*D)]
    linarith only [e,f]
  have zb := zc.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (by positivity : 0 ≤ a*j+b*i+C*D) z 2) (show 0 ≤ 4*d by positivity))
  rcases (show 0 ≤ c by linarith only [xy,sq_nonneg X,sq_nonneg Y]).eq_or_lt with h|h
  · have x0 : X=0 := by nlinarith only [h,xy,sq_nonneg Y]
    have y0 : Y=0 := by nlinarith only [h,xy,sq_nonneg X]
    rw [x0,y0] at kb zb
    refine ⟨0,0,1,0,0,0,?_⟩
    norm_num at kb zb ⊢
    exact ⟨hk,kb,zb⟩
  let s := X / Real.sqrt c
  let t := Y / Real.sqrt c
  have n : (Real.sqrt c)^2 = c := Real.sq_sqrt h.le
  have sn : s * Real.sqrt c = X := div_mul_cancel₀ _ (Real.sqrt_pos.mpr h).ne'
  have tn : t * Real.sqrt c = Y := div_mul_cancel₀ _ (Real.sqrt_pos.mpr h).ne'
  refine ⟨k*s^2+β*t^2,I*s+J*t,s,t,I,J,?_,ub,uv,le_rfl,le_rfl,?_,?_⟩
  · apply (mul_right_cancel₀ h.ne')
    rw [← sn,← tn,mul_pow,mul_pow,n] at xy
    linarith only [xy]
  · apply kb.trans
    rw [← sn,← tn,mul_pow,mul_pow,n]
    exact le_of_eq (by ring)
  · apply zb.trans
    rw [← sn,← tn,← mul_assoc,← mul_assoc J,← add_mul,mul_pow,n]
    exact le_of_eq (by ring)

#print axioms combine
end PairAxis
