import Mathlib
/-! An additional estimate on the four-row band p ≤ 1/10. -/
namespace PCT.Winkel
open Real

lemma auxiliary (a : ℝ) (ha : 2/5 ≤ a) :
    (1-38/25*a)/100 ≤ a*(4/27-a^2*(1-a)) := by
  have H : a*(4/27-a^2*(1-a)) = a*(a+1/3)*(a-2/3)^2 := by ring
  rw [H]
  by_cases hh : 3/5 ≤ a
  · have h1 : 14/25 ≤ a*(a+1/3) := by nlinarith
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (a-2/3))
    nlinarith only [h2, sq_nonneg (a - (2/3 - 19/1400))]
  · have h1 : 22/75 ≤ a*(a+1/3) := by nlinarith
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (a-2/3))
    nlinarith only [h2, sq_nonneg (a-3/5), hh]

theorem band (a b w : ℝ) (hb : 0 ≤ b) (hba : b ≤ a) (ha : a ≤ w)
    (hp : a*b ≤ 1/10) :
    b^2*w+a^2*(1-w)-4*(a*b)^2+(62/25)*(a*b)^2 ≤ 4/27 := by
  have h0 := hb.trans hba
  have hw := mul_nonneg (show 0 ≤ a^2-b^2 by nlinarith) (sub_nonneg.mpr ha)
  have he : a^2*(1-a)+a*(1-38/25*a)*b^2 ≤ 4/27 := by
    by_cases h : 1-38/25*a ≤ 0
    · nlinarith only [mul_nonneg (sq_nonneg (a-2/3)) (show 0 ≤ a+1/3 by linarith),
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h0 h) (sq_nonneg b)]
    by_cases hs : 2/5 ≤ a
    · have hp2 : (a*b)^2 ≤ 1/100 := by nlinarith [mul_nonneg h0 hb]
      have h1 := mul_le_mul_of_nonneg_left hp2 (le_of_not_ge h)
      apply le_of_mul_le_mul_left _ (show 0 < a by linarith)
      nlinarith only [auxiliary a hs,h1]
    · have h1 := mul_le_mul_of_nonneg_left (show b^2 ≤ a^2 by nlinarith)
        (mul_nonneg h0 (le_of_not_ge h))
      nlinarith only [h1,show a^2 ≤ 4/25 by nlinarith, sq_nonneg (a^2-4/25)]
  nlinarith only [hw,he]

/-- Comparison on four rows, without using the simplex argument. -/
theorem four_row (a b w : ℝ) (hb : 0 ≤ b) (hba : b ≤ a) (ha : a ≤ w)
    (hm : a+b ≤ 1) :
    b^2*w+a^2*(1-w)-4*(a*b)^2+(64/27)*(a*b)^2 ≤ 4/27 := by
  have h0 := hb.trans hba
  have hw := mul_nonneg (show 0 ≤ a^2-b^2 by nlinarith) (sub_nonneg.mpr ha)
  have he : a^2*(1-a)+a*(1-44/27*a)*b^2 ≤ 4/27 := by
    by_cases h : 1-44/27*a ≤ 0
    · nlinarith only [mul_nonneg (sq_nonneg (a-2/3)) (show 0 ≤ a+1/3 by linarith),
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h0 h) (sq_nonneg b)]
    by_cases hs : 1/2 ≤ a
    · have h1 := mul_le_mul_of_nonneg_left (show b^2 ≤ (1-a)^2 by nlinarith)
        (mul_nonneg h0 (le_of_not_ge h))
      have hc : 0 ≤ (1/4-a*(1-a))*(1-44/27*(1/4+a*(1-a))) := by
        apply mul_nonneg <;> nlinarith [sq_nonneg (a-1/2)]
      nlinarith only [h1,hc]
    · have h1 := mul_le_mul_of_nonneg_left (show b^2 ≤ a^2 by nlinarith)
        (mul_nonneg h0 (le_of_not_ge h))
      nlinarith only [h1,show a^2 ≤ 1/4 by nlinarith, sq_nonneg (a^2-1/4)]
  nlinarith only [hw,he]

end PCT.Winkel
