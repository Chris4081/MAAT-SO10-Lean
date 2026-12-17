import MAATSO10.Lower
import MAATSO10.Positive
import MAATSO10.Estimate
import MAATSO10.MatrixProof
noncomputable section
namespace MAAT

def HessianCandidate (v a b l : ℝ) (F : Four → ℝ) :=
  Invariant F ∧ GlobalAt F (X₀ v) ∧ Hess F (X₀ v) = Hess (V v a b l) (X₀ v)
def JetCandidate (v a b l : ℝ) (F : Four → ℝ) :=
  Invariant F ∧ GlobalAt F (X₀ v) ∧ ∀ x, Orbit v x → SameJet 3 F (V v a b l) x
def degrees (A : (Four → ℝ) → Prop) : Set ℕ := {n | ∃ F, A F ∧ DegreeLE n F}

/-- Target on page 2. The set of degree caps is upward closed. Its least element
is the least possible total degree. -/
def TheoremOne (v a b l : ℝ) : Prop :=
  IsLeast (degrees (HessianCandidate v a b l)) 6 ∧
  IsLeast (degrees (JetCandidate v a b l)) 6 ∧
  ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ K > K₀,
    JetCandidate v a b l (Vhat v a b l K) ∧ ExactGround v (Vhat v a b l K) ∧
    DegreeLE 6 (Vhat v a b l K) ∧ ¬ DegreeLE 5 (Vhat v a b l K)

theorem jet_to_hessian {v a b l : ℝ} {F : Four → ℝ} (h : JetCandidate v a b l F) :
    HessianCandidate v a b l F :=
  ⟨h.1,h.2.1,h.2.2 _ (reference_mem v) 2 (by decide)⟩

/-- Conditional composition only. Each remaining proof obligation is an explicit
argument, so a dependency audit alone does not close Theorem 1. -/
theorem theorem_one_of_inputs {v a b l : ℝ} (h : Conditions v a b l)
    (bound : ∀ X, wedgeSq X ≤ D X) (zd : ZeroDefect v) (loc : LocalOrbit v a b l)
    (span : ReflectionSpan) : TheoremOne v a b l := by
  obtain ⟨K₀,h₀,he⟩ := global_stability h bound zd loc
  have good : ∀ K > K₀, JetCandidate v a b l (Vhat v a b l K) := by
    intro K hk
    exact ⟨invariantVhat _ _ _ _ _, (he K hk _).mpr (reference_mem v),
      fun _ hx => orbit_jet _ _ _ _ _ hx⟩
  have low : ∀ n ∈ degrees (HessianCandidate v a b l), 6 ≤ n := by
    rintro n ⟨F,⟨inv,hm,hh⟩,hd⟩
    by_contra! hlt
    exact lower_degree h span inv hm hh (hd.mono (by omega))
  have g := good (K₀+1) (by linarith)
  refine ⟨⟨⟨_,jet_to_hessian g,DegreeLE.stabilizer _ _ _ _ _⟩,fun _ hn => low _ hn⟩,
    ⟨⟨_,g,DegreeLE.stabilizer _ _ _ _ _⟩,?_⟩,K₀,h₀,?_⟩
  · rintro n ⟨F,hF,hd⟩; exact low n ⟨F,jet_to_hessian hF,hd⟩
  · intro K hk
    exact ⟨good K hk,he K hk,sextic_exact h.1 (lt_of_le_of_lt h₀ hk)⟩

theorem degree_lower_of_count {v a b l : ℝ} (h : Conditions v a b l)
    (hu : RankUpper) {F : Four → ℝ} (hf : HessianCandidate v a b l F) : ¬ DegreeLE 5 F :=
  lower_degree h (span_of_count hu) hf.1 hf.2.1 hf.2.2

theorem stabilization_of_geometry {v a b l : ℝ} (h : Conditions v a b l)
    (transfer : HodgeTransfer) :
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ K > K₀, ExactGround v (Vhat v a b l K) :=
  global_stability h (wedge_bound transfer) (zero_defect h.1)
    (local_orbit h)

/-- Alternative route via the nine-dimensional normal form. -/
theorem theorem_one_reduction {v a b l : ℝ} (h : Conditions v a b l)
    (transfer : HodgeTransfer)
    (count : RankUpper) : TheoremOne v a b l :=
  theorem_one_of_inputs h (wedge_bound transfer) (zero_defect h.1)
    (local_orbit h) (span_of_count count)
end MAAT
