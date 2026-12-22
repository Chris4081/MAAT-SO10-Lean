import Mathlib
namespace Cloud91561

-- u,w,t are masses on zero, one, two spare external axes. d is not normalized.
theorem defect (d u w t f j x y : ℝ)
    (hu : 0 ≤ u) (hw : 0 ≤ w) (ht : 0 ≤ t) (hd : d = u+w+t)
    (hf : 0 ≤ f) (hx : x^2 = u) (hy : y^2 = t) (hpair : f ≤ 2*x*y+w)
    (hj : j ≤ u+4/3*w+3/2*t) :
    8*d*j+f^2 ≤ 12*d^2 := by
  have B : f^2 ≤ (4*u+4/3*w)*d := by
    have H := pow_le_pow_left₀ hf hpair 2
    have E : (4*u+4/3*w)*(t+3/4*w)-(2*x*y+w)^2 = w/3*(3*x-2*y)^2 := by
      rw [← hx, ← hy]
      ring
    have G := mul_nonneg (show 0 ≤ w/3 by linarith) (sq_nonneg (3*x-2*y))
    have R := mul_nonneg (show 0 ≤ 4*u+4/3*w by linarith) (show 0 ≤ d-(t+3/4*w) by linarith)
    linarith only [H,E,G,R]
  have H := mul_le_mul_of_nonneg_left hj (show 0 ≤ d by linarith)
  have D : d*d = d*(u+w+t) := by rw [hd]
  linarith only [H,B,D]

theorem cut (Z2 : ℝ) (z : Z2 = 0.45^2)
    (bound : Z2 ≤ 4*0.25*0.14*(3/2-0.0989^2/(8*0.14^2))) : False := by
  norm_num at bound
  linarith
#print axioms defect
#print axioms cut
end Cloud91561
