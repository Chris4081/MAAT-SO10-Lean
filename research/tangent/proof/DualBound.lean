import TestRest

noncomputable section
namespace Rest
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 8500000

/-- The measured squared pairing gives a lower bound on the missed
    projection cost, with no division and no inverse Gram matrix. -/
theorem dual_credit (x : Input) (j : Fin 210) (y : PairSpace)
    (hy : y ∈ (plane (lowPart x j) j)ᗮ) :
    5/3*(disjointMass x j)^2*‖⟪y,square x j⟫_ℂ‖^2 ≤ paid x j * ‖y‖^2 := by
  rw [low_plane] at hy
  have g := (Submodule.mem_orthogonal' _ _).mp hy _
    ((plane x j).starProjection_apply_mem (square x j))
  have a : ⟪y,defect x j⟫_ℂ = ⟪y,square x j⟫_ℂ := by rw [defect,inner_sub_right,g,sub_zero]
  have z := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm y (defect x j) (𝕜:=ℂ)) 2
  rw [a,mul_pow] at z
  unfold paid
  linarith only [mul_le_mul_of_nonneg_left z (sq_nonneg (disjointMass x j))]

def signedTest (x : Input) (j : Fin 210) :=
  estimate x (orbitalK x) j ≤ 0 ∨
    ∃ y ∈ (plane (lowPart x j) j)ᗮ, 0 < ‖y‖^2 ∧
      estimate x (orbitalK x) j * ‖y‖^2 ≤ 5/3*(disjointMass x j)^2*‖⟪y,square x j⟫_ℂ‖^2

theorem credit_iff (x : Input) (j : Fin 210) :
    signedTest x j ↔ estimate x (orbitalK x) j ≤ paid x j := by
  constructor
  · rintro (t|⟨y,hy,ny,h⟩)
    · exact t.trans (by unfold paid;positivity)
    exact le_of_mul_le_mul_right (h.trans (dual_credit x j y hy)) ny
  intro t
  by_cases z : square x j ∈ plane x j
  · left
    simpa [paid,defect,Submodule.starProjection_eq_self_iff.mpr z] using t
  obtain ⟨hy,e,n⟩ := witness x j z
  refine Or.inr ⟨defect x j,hy,n,?_⟩
  rw [e,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  unfold paid at t
  linarith only [mul_le_mul_of_nonneg_right t n.le]

theorem signed_iff :
    IsGreatest {q : ℝ | ∃ ψ : State, Alternating ψ ∧ normalized ψ ∧
        p₁ ψ = 7/54 ∧ p₂ ψ = q} (89/972) ↔
    ∃ x : Input, N x = 1 ∧ P₁ x = 7/54 ∧ Diag x ∧ Ten.Maximal x ∧
      ∃ j : Fin 210, 0 < bladeWeight x (orbitalK x) j ∧ 0 < ‖x j‖^2 ∧ signedTest x j := by
  simp only [credit_iff]
  exact goal_iff

end Rest
#check Rest.dual_credit
#print axioms Rest.dual_credit
#check Rest.credit_iff
#print axioms Rest.credit_iff
#check Rest.signed_iff
#print axioms Rest.signed_iff
