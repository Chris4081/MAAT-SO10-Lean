import MAATSO10.Total
import MAATSO10.Minimum

namespace MAAT

theorem stabilization {v a b l : ℝ} (h : Conditions v a b l) :
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ K > K₀, ExactGround v (Vhat v a b l K) :=
  global_stability h wedge_le_defect (zero_defect h.1) (local_orbit h)

/-- Theorem 1 of Same Hessian, Different Ground States, v1.1.
Only the original parameter conditions are required. -/
theorem theorem_one {v a b l : ℝ} (h : Conditions v a b l) : TheoremOne v a b l :=
  theorem_one_of_wedge h wedge_le_defect

end MAAT
