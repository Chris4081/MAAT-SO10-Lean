import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
noncomputable section
namespace VZero
-- Scalar data of the eight-term example. Incidences checked in cancellation.py.
theorem witness :
    ∃ t r : ℝ, 0.06 < t ∧ t < 0.08 ∧ 0 < r ∧ 5*t+3*r=1 ∧
    2*(2/3-4*t/3)^2+(2/3-t/3)^2+(1-4*t)^2+2*(2*t)^2+
      2*(1/3+t/3)^2+(1/3+4*t/3)^2+t^2=56/27 ∧
    1/3+4*t/3 < 2/3-4*t/3 ∧ 1/3+4*t/3 < 1-4*t ∧
    2*t+3*r>0.76 ∧ (2*t-2*t)^2=0 ∧ 4*t^2<31/27 := by
  have sq := Real.sq_sqrt (show (0:ℝ) ≤ 13 by norm_num)
  have lo : 3.5 ≤ Real.sqrt 13 := by nlinarith [Real.sqrt_nonneg 13]
  have hi : Real.sqrt 13 ≤ 3.7 := by nlinarith
  let t := (12-2*Real.sqrt 13)/69
  have eq : 207*t^2-72*t+4=0 := by unfold t; linarith only [sq]
  have l : 0.06 < t := by unfold t; linarith
  have h : t < 0.08 := by unfold t; linarith
  refine ⟨t,(1-5*t)/3,l,h,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith only [eq,h,l]
#print axioms witness
end VZero
