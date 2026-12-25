import PeakGap
import SumGap
import WeightTarget

noncomputable section
namespace LinearF
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single Rest BasisF Finset
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 4500000

/-- A simultaneous linear bound in every frame, for the original alternating tensor. -/
theorem tensor_linear (ψ : State) (alt : Alternating ψ) (n : normalized ψ)
    (p : p₁ ψ = 7/54) (q : ℝ) (b : 89 < q) (u : q ≤ 972*p₂ ψ) :
    ∀ U : Matrix10, Unitary16.Unitary U →
      let x := Cut16.move U (compress ψ)
      (q-89)/540000000 < oneMass x ∧ ∃ A B : Tile, (A ∩ B).card = 1 ∧
        (q-89)/200000000000 < ‖load x A‖^2 * ‖load x B‖^2 := by
  intro U hu x
  obtain ⟨nx,px,g⟩ := transport ψ alt n p U hu
  have v : q ≤ 972*P₂ x := by rw [show P₂ x = _ from g];exact u
  have h := peak_bound x nx px (b.trans_le v)
  have f := mass_bound x nx px (b.trans_le v)
  obtain ⟨⟨A,B⟩,_,e⟩ := exists_mem_eq_sup' univ_nonempty (Single.term x)
  change maxOne x = _ at e
  rw [e] at h
  refine ⟨by linarith only [f,v],?_⟩
  simp only [Single.term] at h
  split at h
  · exact ⟨A,B,by assumption,by linarith only [h,v]⟩
  linarith only [h,b,v]

theorem cloud_linear (ψ : State) (alt : Alternating ψ) (n : normalized ψ)
    (p : p₁ ψ = 7/54) (q : ℝ) (b : 89 < q) (u : q ≤ 972*p₂ ψ) :
    ∀ U : Matrix10, Unitary16.Unitary U →
      let x := Cut16.move U (compress ψ)
      (q-89)/20000000000 < oneMass x ∧ ∃ A B : Tile, (A ∩ B).card = 1 ∧
        (q-89)/1000000000000 < ‖load x A‖^2 * ‖load x B‖^2 := by
  intro U hu x
  obtain ⟨f,A,B,h,g⟩ := tensor_linear ψ alt n p q b u U hu
  exact ⟨by unfold x;linarith only [b,f],A,B,h,by unfold x;linarith only [b,g]⟩

end LinearF
#check LinearF.tensor_linear
#print axioms LinearF.tensor_linear
#check LinearF.cloud_linear
#print axioms LinearF.cloud_linear
