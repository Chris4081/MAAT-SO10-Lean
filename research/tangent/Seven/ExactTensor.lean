import Seven.ExactNorm
noncomputable section
namespace Seven
open Ten FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6500000

/-- The selected phase family in the original normalized antisymmetric tensor space.
    Every real multiplier is tested and all degenerate natural frames are covered. -/
theorem tensorPhaseLoss (q : ℝ) (lo : 65 < q) (hi : q < 89) :
    ∃ ψ : State, Alternating ψ ∧ normalized ψ ∧ p₁ ψ = 7/54 ∧ 972*p₂ ψ = q ∧
      Diag (compress ψ) ∧ Eqns (compress ψ) (9/40*(89-q)) ∧ (∀ k, ¬Slope (compress ψ) k) ∧
      ∀ U : Matrix10, Unitary16.Unitary U → Diag (Cut16.move U (compress ψ)) → ∀ m : ℝ,
      ∑ A ∈ triples, loss (Cut16.move U (compress ψ)) m A =
        8*(89-q)*(q-64)/1215 + (m-1+(89-q)/40)^2*(1280/729) := by
  obtain ⟨x,n,p,dg,score,e,no,each⟩ := phaseScoreExact q lo hi
  refine ⟨tensor (load x),tensor_alt _,(tensor_norm _ (load_grade _)).trans
    ((load_norm _).trans n),p,score,?_⟩
  rw [compress_tensor]
  exact ⟨dg,e,no,each⟩

theorem tensor88 :
    ∃ ψ : State, Alternating ψ ∧ normalized ψ ∧ p₁ ψ = 7/54 ∧ 972*p₂ ψ = 88 ∧
      Diag (compress ψ) ∧ Eqns (compress ψ) (9/40) ∧ (∀ k, ¬Slope (compress ψ) k) ∧
      ∀ U : Matrix10, Unitary16.Unitary U → Diag (Cut16.move U (compress ψ)) →
        (∑ A ∈ triples, loss (Cut16.move U (compress ψ)) (39/40) A = 64/405) ∧
        ∀ m : ℝ, 64/405 ≤ ∑ A ∈ triples, loss (Cut16.move U (compress ψ)) m A ∧
          ((∑ A ∈ triples, loss (Cut16.move U (compress ψ)) m A) = 64/405 ↔ m = 39/40) := by
  obtain ⟨ψ,alt,n,p,score,dg,e,no,each⟩ := tensorPhaseLoss 88 (by norm_num) (by norm_num)
  norm_num at e
  refine ⟨ψ,alt,n,p,score,dg,e,no,?_⟩
  intro U hu d
  constructor
  · rw [each U hu d]
    norm_num
  intro m
  rw [each U hu d]
  constructor
  · linarith only [sq_nonneg (m-39/40)]
  constructor
  · intro h
    have z : (m-39/40)^2 = 0 := by linarith only [h]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp z)
  rintro rfl
  norm_num

end Seven
#check Seven.tensorPhaseLoss
#print axioms Seven.tensorPhaseLoss
#check Seven.tensor88
#print axioms Seven.tensor88
