import BFProj.Common
import Support91

/-! A scalar counterexample to identifying the two intermediate predicates.
It is not a four-form and does not disprove either field-level bound. -/
namespace Joint91

theorem separate :
    BFProj.Common 1.003 1.22 ∧ ¬ PositiveCap.Common 1.003 1.22 := by
  constructor
  · refine ⟨1/36,_,_,0.6,0.8,0.7,1,by norm_num,by norm_num,rfl,rfl,
      by norm_num,by norm_num,by norm_num,?_,by norm_num⟩
    have a : (0.166 : ℝ) ≤ Real.sqrt (1/36) := by
      apply Real.le_sqrt_of_sq_le
      norm_num
    have b : (1.979 : ℝ) ≤ Real.sqrt (4-3*(1/36)) := by
      apply Real.le_sqrt_of_sq_le
      norm_num
    have c : (0.971 : ℝ) ≤ Real.sqrt (1-2*(1/36)) := by
      apply Real.le_sqrt_of_sq_le
      norm_num
    linarith only [a,b,c]
  · rintro ⟨_,h|⟨w,p,g⟩⟩
    · norm_num at h
    · linarith only [p,g,sq_nonneg (w-0.7)]

end Joint91
#print axioms Joint91.separate
