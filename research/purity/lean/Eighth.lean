import Cascade
noncomputable section
namespace VZero
open SharedR
set_option maxHeartbeats 12000000
set_option maxRecDepth 8000

def Eighth (W j t R : ℝ) : Prop :=
  ∃ q x : ℝ, q ≤ t ∧ R ≤ 4*x*(1-j-x) ∧
    Base (1+136/25*j) (161/25*W-136/25*R) (161/25*q-136/25*x)

theorem eighth_cut (W j t R : ℝ) (hw : 31/27 ≤ W) (hj : 0.038 ≤ j)
    (floor : W-R ≤ 6*j*(1-j)) (h : Eighth W j t R) :
    217/500 < t+9/5*j := by
  obtain ⟨q,x,qu,rr,b⟩ := h
  have scaled := base _ _ _ b
  by_contra! h
  have z : 0 ≤ 217/500-9/5*j-q := by linarith
  linarith only [hw,rr,scaled,floor,z,mul_nonneg (sub_nonneg.mpr hj) z,
    sq_nonneg (217/500-9/5*j-q),sq_nonneg (x-(-178853*j/431690 + 6256*q/6167 + 737/86338)),sq_nonneg (j-29290263396/290512939775)]
#print axioms eighth_cut
end VZero
