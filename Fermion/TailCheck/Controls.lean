import TailCheck.Average
noncomputable section
namespace MAAT.TailChecks
open MaatisTail
/-- Scalar control only. The five entries are .18 (four times) and .26.
    Each deletion is placed at its own preferred U. No field is asserted. -/
theorem separated :
    let q : ℝ := 0.98
    let w : ℝ := 1.356
    let v := 3*(0.18:ℝ)^2+0.26^2-(3*0.18+0.26)^2/4
    w < g (q+1.5*0.18) 0.18 ∧ w < g (q+1.5*0.26) 0.26 ∧
    g (q+1.5*0.18) 0.18 < w+(60/59)*v := by
  norm_num [g]

/-- At fixed W = 1.36 this is a limit on the scalar g-certificate,
    not an existence result for a four-form. -/
theorem endpoint :
    g 1.24879 (1.24879/6.5) < 1.36 ∧ 1.36 < g 1.2488 (1.2488/6.5) := by
  norm_num [g]
end MAAT.TailChecks
#print axioms MAAT.TailChecks.separated
#print axioms MAAT.TailChecks.endpoint
