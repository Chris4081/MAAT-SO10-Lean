import Mathlib.Tactic
noncomputable section
namespace Polar
set_option maxHeartbeats 5500000
-- r is normalized, the variables X,Y are row product bounds.
theorem necessary (u r : ℝ)
    (hu : (0.34:ℝ)^2=4*0.13885^2+0.0769167^2+4*0.0769167*u)
    (hz : 0.40975^2 ≤ 4*0.1263*(1.28+0.523*r)*
      (0.27045-0.523/1.523*u^2/0.0952)) :
    0.3149374 < r := by
  have v : u = (0.34^2-4*0.13885^2-0.0769167^2)/(4*0.0769167) := by
    linarith only [hu]
  rw [v] at hz
  linarith only [hz]

theorem window7 (L w X Y r : ℝ) (low : 0.2 ≤ L) (high : L ≤ 0.8)
    (mass : 0.609*(1200/1201) ≤ w)
    (first : X^2 ≤ L*w) (last : Y^2 ≤ (1-L)*(1-w))
    (p : Real.sqrt r ≤ 49/1201*X+1200/1201*Y)
    (need : 0.3149374 < r) : L < 0.2383 ∧ w < 0.626 := by
  have h : 0.56119 < Real.sqrt r := by
    rw [Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 0.56119)]
    linarith only [need]
  have small (a b : ℝ) : 2*a*X ≤ a^2*L+w ∧ 2*b*Y ≤ b^2*(1-L)+(1-w) := by
    constructor
    · apply le_of_mul_le_mul_left _ (show 0 < L by linarith)
      linarith only [first,sq_nonneg (a*L-X)]
    · apply le_of_mul_le_mul_left _ (show 0 < 1-L by linarith)
      linarith only [last,sq_nonneg (b*(1-L)-Y)]
  constructor
  · obtain ⟨f,g⟩ := small 1.598 0.717
    linarith only [p,h,f,g,mass]
  · obtain ⟨f,g⟩ := small 1.77 0.684
    linarith only [p,h,f,g,low]
#print axioms necessary
#print axioms window7
end Polar
