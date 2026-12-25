import Orbit89.Stability
/- Cloud scalar argument, minimal imports. Remove the unused q ≥ 0 hypothesis. -/
namespace Cloud1060
theorem mass {a b d e t m r : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d)
    (ht : 0 ≤ t) (bal : e = a - 1/3 + (t+b-d)/2)
    (cost : b+d+1.5*(a-3*e)^2 ≤ m)
    (hr : 0 ≤ r) (cap : m ≤ 1.5*r^2) :
    |a-1/2| ≤ (r + 1.5*(t+m))/2 := by
  have sq : (a-3*e)^2 ≤ r^2 := by linarith
  have bd : b+d ≤ m := by linarith [sq_nonneg (a-3*e)]
  have up : a-3*e ≤ r := le_of_sq_le_sq sq hr
  have lo : -(a-3*e) ≤ r := le_of_sq_le_sq (by rw [neg_sq]; exact sq) hr
  rw [abs_le]
  constructor <;> linarith

theorem small {B s q : ℝ} (b : 0 ≤ B) (lo : 0.484 ≤ s)
    (h : 1-s^2 ≤ q)
    (fit : 0.532*q ≤ (110/3)*5*(25/11)*B) (up : s ≤ 1) :
    2*(1-s) ≤ 1060*B := by
  linarith only [b,h,fit,mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr up)]

theorem mid {B s : ℝ} (b : 1/800 ≤ B) (lo : 0.44 ≤ s) :
    2*(1-s) ≤ 1060*B := by linarith
#check mass
#print axioms mass
#check small
#print axioms small
#check mid
#print axioms mid
end Cloud1060
