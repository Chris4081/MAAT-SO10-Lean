import JointGap
/- Repaired scalar core for the two-plane certificate. -/
namespace CloudTwo
theorem cross (a b c u v : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : c^2 ≤ 4*a*b) :
    0 ≤ a*u^2 + b*v^2 + c*u*v := by
  have h1 := mul_le_mul_of_nonneg_right h (sq_nonneg (u*v))
  have h2 : (c*u*v)^2 ≤ (a*u^2+b*v^2)^2 := by
    linarith only [h1,sq_nonneg (a*u^2-b*v^2)]
  have p : 0 ≤ a*u^2+b*v^2 := by positivity
  by_contra! neg
  have t : 0 < -(c*u*v) - (a*u^2+b*v^2) := by linarith
  have s : 0 < -(c*u*v) + (a*u^2+b*v^2) := by linarith
  linarith only [mul_pos t s,h2]

theorem diamond (y r s t a b : ℝ) (hy : 0 ≤ y) (hr : 0 ≤ y+r)
    (hs : 0 ≤ y+s) (hp : 0 ≤ y+t) (hm : 0 ≤ y-t)
    (h : |a|+|b| ≤ 1) :
    0 ≤ y+r*a^2+s*b^2+2*t*a*b := by
  have z : (|a|+|b|)^2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (by positivity : 0 ≤ |a|+|b|) h 2
  have v := mul_nonneg hy (sub_nonneg.mpr z)
  rw [add_sq,sq_abs,sq_abs] at v
  have g : 0 ≤ y * |a| * |b|+t*a*b := by
    rw [mul_assoc,← abs_mul]
    rcases le_total 0 (a*b) with e|e
    · rw [abs_of_nonneg e];linarith only [mul_nonneg hp e]
    · rw [abs_of_nonpos e];linarith only [mul_nonneg hm (neg_nonneg.mpr e)]
  linarith only [v,g,mul_nonneg hr (sq_nonneg a),mul_nonneg hs (sq_nonneg b)]

theorem escape :
    (212:ℝ)+12*(-12)^2+84*4^2+2*(27*(-12)+30*4+30*(-12)*4) = -4 := by norm_num
end CloudTwo
#check CloudTwo.cross
#print axioms CloudTwo.cross
#check CloudTwo.diamond
#print axioms CloudTwo.diamond
#check CloudTwo.escape
#print axioms CloudTwo.escape
