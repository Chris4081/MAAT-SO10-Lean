import ParityRest

noncomputable section
namespace Rest
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 8500000

/-- The selection question by itself, without a sign condition. -/
def Selection : Prop :=
  ∃ x : Input, N x = 1 ∧ P₁ x = 7/54 ∧ Diag x ∧ Ten.Maximal x ∧
    ∃ j : Fin 210, 0 < bladeWeight x (orbitalK x) j ∧ 0 < ‖x j‖^2 ∧
      bladeResidual x (orbitalK x) j ∈ plane x j

theorem selection_iff : Selection ↔
    ∃ x : Input, N x = 1 ∧ P₁ x = 7/54 ∧ Diag x ∧ Ten.Maximal x ∧
      ∃ j : Fin 210, 0 < bladeWeight x (orbitalK x) j ∧ 0 < ‖x j‖^2 ∧
        ∀ y ∈ (plane (lowPart x j) j)ᗮ, ⟪y,square x j⟫_ℂ = 0 := by
  constructor
  · rintro ⟨x,n,p,dg,mx,j,b,a,h⟩
    exact ⟨x,n,p,dg,mx,j,b,a,(dual x j).mp
      ((active x n p dg _ (known_slope x n p dg mx) j b a).mp h)⟩
  rintro ⟨x,n,p,dg,mx,j,b,a,h⟩
  exact ⟨x,n,p,dg,mx,j,b,a,(active x n p dg _ (known_slope x n p dg mx) j b a).mpr
    ((dual x j).mpr h)⟩

theorem even_maximum :
    IsGreatest {q : ℝ | ∃ ψ : State, Alternating ψ ∧ normalized ψ ∧ p₁ ψ = 7/54 ∧
      EvenSupport (compress ψ) ∧ p₂ ψ = q} (89/972) := by
  constructor
  · refine ⟨Purity16.tensor (load starState),tensor_alt _,
      (tensor_norm _ (load_grade _)).trans ((load_norm _).trans star_data.1.1),
      star_data.1.2.1,by rw [compress_tensor];exact star_even,?_⟩
    change P₂ starState = _
    linarith only [star_data.2]
  rintro q ⟨ψ,a,n,p,h,rfl⟩
  have nx : N (compress ψ) = 1 := by
    rw [N,← load_norm,← tensor_norm _ (load_grade _),tensor_compress ψ a];exact n
  have px : P₁ (compress ψ) = 7/54 := by rw [P₁,tensor_compress ψ a,p]
  have z := even_bound _ nx px h
  rw [P₂,tensor_compress ψ a] at z
  linarith only [z]

theorem selection_of_even (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (mx : Ten.Maximal x) (ev : EvenSupport x) : Selection := by
  have cap := even_bound x n p ev
  have ms : Ten.Maximal starState := by
    intro y ny py
    linarith only [star_data.2,mx y ny py,cap]
  have f := phBoundary 3 (Real.sqrt (1/18)) (by norm_num) (Real.sq_sqrt (by norm_num))
  rw [phStar] at f
  have k := read_k _ star_data.1.1 star_diag (by rw [reference_check.2.1];norm_num) 0
    ((reference_check.1 0).mpr rfl)
  apply selection_iff.mpr
  refine ⟨starState,star_data.1.1,star_data.1.2.1,star_diag,ms,phIndex,?_,?_,
    (dual _ _).mp star_member⟩
  · rw [k,bladeWeight,reference_check.2.1,f.2.2.1]
    norm_num [mu]
  rw [f.1];norm_num

theorem no_selection (h : ¬Selection) :
    ∃ ψ : State, Alternating ψ ∧ normalized ψ ∧ p₁ ψ = 7/54 ∧
      (∀ φ : State, Alternating φ → normalized φ → p₁ φ = 7/54 → p₂ φ ≤ p₂ ψ) ∧
      89 < 972*p₂ ψ ∧ 972*p₂ ψ < 90.69808 := by
  obtain ⟨m,⟨⟨ψ,a,n,p,rfl⟩,le⟩,lo,hi⟩ := tensorMaximumTight
  refine ⟨ψ,a,n,p,fun φ b u q => le ⟨φ,b,u,q,rfl⟩,?_,by linarith only [hi]⟩
  by_contra! bad
  have ms : Ten.Maximal starState := by
    intro y ny py
    have e : P₂ y ≤ p₂ ψ := le ⟨Purity16.tensor (load y),tensor_alt _,
      (tensor_norm _ (load_grade _)).trans ((load_norm _).trans ny),py,rfl⟩
    linarith only [e,bad,star_data.2]
  exact h (selection_of_even starState star_data.1.1 star_data.1.2.1 ms star_even)

end Rest
#check Rest.selection_iff
#print axioms Rest.selection_iff
#check Rest.even_maximum
#print axioms Rest.even_maximum
#check Rest.selection_of_even
#print axioms Rest.selection_of_even
#check Rest.no_selection
#print axioms Rest.no_selection
