import New91.Cut
/-! Scalar support polygon. Its upper right frontier has three vertices. -/
namespace New91
set_option maxHeartbeats 500000

theorem scalar (u v p w : ℝ) (u0 : 0 ≤ u) (v0 : 0 ≤ v)
    (hu : u ≤ 5/4 + (11/12)*p) (hv : v ≤ (15/8)*p)
    (h2 : v + 2*u ≤ 5/2 + (13/4)*p) (h4 : v + 4*u ≤ 5 + 5*p)
    (left : 2*(5/4+(11/16)*p)^2 + ((15/8)*p)^2 < 10*w)
    (mid : 2*(5/4+(7/8)*p)^2 + ((3/2)*p)^2 < 10*w)
    (right : 2*(5/4+(11/12)*p)^2 + ((4/3)*p)^2 < 10*w) :
    2*u^2 + v^2 < 10*w := by
  rcases le_or_gt u (5/4+(11/16)*p) with l | l
  · linarith only [left,pow_le_pow_left₀ v0 hv 2,pow_le_pow_left₀ u0 l 2]
  have p0 : 0 < p := by linarith only [hu,l]
  rcases le_or_gt u (5/4+(7/8)*p) with m | m
  · have m1 := pow_le_pow_left₀ v0 (show v ≤ 5/2+(13/4)*p-2*u by linarith only [h2]) 2
    have d := mul_nonneg (sub_nonneg.mpr l.le) (sub_nonneg.mpr m)
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ (3/16)*p by positivity)
    linarith only [mul_pos (sub_pos.mpr l) (sub_pos.mpr mid),
      mul_nonneg (sub_nonneg.mpr m) (sub_pos.mpr left).le,mul_le_mul_of_nonneg_right m1 p0.le,
      mul_nonneg d p0.le]
  have m1 := pow_le_pow_left₀ v0 (show v ≤ 5+5*p-4*u by linarith only [h4]) 2
  have d := mul_nonneg (sub_nonneg.mpr m.le) (sub_nonneg.mpr hu)
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (1/24)*p by positivity)
  linarith only [mul_pos (sub_pos.mpr m) (sub_pos.mpr right),
    mul_nonneg (sub_nonneg.mpr hu) (sub_pos.mpr mid).le,mul_le_mul_of_nonneg_right m1 p0.le,
    mul_nonneg d p0.le]

end New91
