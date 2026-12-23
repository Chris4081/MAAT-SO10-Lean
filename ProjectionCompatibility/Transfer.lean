import Mathlib
-- Inputs concern shared witnesses, not independent existential bounds.
namespace ProjectionCompatibility
theorem pair (x y u v : ℝ) :
    (x*u+y*v)^2 ≤ (x^2+y^2)*(u^2+v^2) := by
  nlinarith only [sq_nonneg (x*v-y*u)]

theorem charge (E A b t : ℝ)
    (h : E ≤ A*(b-t)+(1-A)*t) :
    E + (2*A-1)*t ≤ A*b := by linarith

theorem monotone (L A b t : ℝ) (h : L ≤ A) (ht : 2*t ≤ b) :
    L*b-(2*L-1)*t ≤ A*b-(2*A-1)*t := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr ht)]

theorem transfer (m P G alpha beta p e t : ℝ)
    (ha : 0 < alpha) (hg : 0 ≤ G) (he : 0 ≤ e)
    (ht : 0 ≤ t) (htp : 2*alpha*t ≤ alpha*beta-p)
    (hp : alpha*(beta-2*e) ≤ p) (hm : m ≤ P+G*(2-e^2)) :
    m ≤ P+G*(2-t^2) := by
  have hte : t ≤ e := by
    by_contra! h
    nlinarith only [htp,hp,mul_pos ha (sub_pos.mpr h)]
  have hs : t^2 ≤ e^2 := by nlinarith
  exact hm.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub_left hs _) hg))
end ProjectionCompatibility
