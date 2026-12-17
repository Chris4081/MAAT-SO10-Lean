import MAATSO10.TheoremOne
import MAATSO10.Upper
noncomputable section
namespace MAAT

theorem minimal_hessian_bound {v a b l : ℝ} (h : Conditions v a b l)
    {F : Four → ℝ} (hf : HessianCandidate v a b l F) : ¬ DegreeLE 5 F :=
  degree_lower_of_count h rank_upper hf

theorem minimal_jet_bound {v a b l : ℝ} (h : Conditions v a b l)
    {F : Four → ℝ} (hf : JetCandidate v a b l F) : ¬ DegreeLE 5 F :=
  minimal_hessian_bound h (jet_to_hessian hf)

theorem theorem_one_of_wedge {v a b l : ℝ} (h : Conditions v a b l)
    (bound : ∀ X, wedgeSq X ≤ D X) : TheoremOne v a b l :=
  theorem_one_of_inputs h bound (zero_defect h.1) (local_orbit h) invariant_span
end MAAT
