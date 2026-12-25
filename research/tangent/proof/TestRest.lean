import ActiveRest

noncomputable section
namespace Rest
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 8500000

def paid (x : Input) (j : Fin 210) :=
  5/3*(disjointMass x j)^2*‖defect x j‖^2

theorem star_member : square starState phIndex ∈ plane starState phIndex := by
  have f := phBoundary 3 (Real.sqrt (1/18)) (by norm_num) (Real.sq_sqrt (by norm_num))
  rw [phStar] at f
  have b : 0 < bladeWeight starState 0 phIndex := by
    rw [bladeWeight,reference_check.2.1,f.2.2.1]
    norm_num [mu]
  apply (active _ star_data.1.1 star_data.1.2.1 star_diag _ reference_slope phIndex b
    (by rw [f.1];norm_num)).mp
  have q := minimum_distance _ star_data.1.1 star_data.1.2.1 star_diag _ reference_slope phIndex
  rw [star_cost.1,star_data.2] at q
  have z : ‖bladeResidual starState 0 phIndex - best starState 0 phIndex‖^2 = 0 := by
    linarith only [q]
  rw [sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp z))]
  exact Submodule.starProjection_apply_mem _ _

theorem corrected (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (mx : Ten.Maximal x) (j : Fin 210)
    (b : 0 < bladeWeight x (orbitalK x) j) (a : 0 < ‖x j‖^2)
    (test : estimate x (orbitalK x) j ≤ paid x j) : 972*P₂ x ≤ 89 := by
  have s := known_slope x n p dg mx
  have e := positive_mass x n p dg _ s j b a
  have h := (upper x n p dg mx _ s j).trans test
  rw [Rest.budget x n p dg _ s j,paid] at h
  by_contra! hi
  have z := mul_pos (mul_pos (mul_pos (show (0:ℝ) < 2 by norm_num) e) (mul_pos b a))
    (div_pos (sub_pos.mpr hi) (show (0:ℝ) < 27 by norm_num))
  linarith only [z,h]

/-- Does not demand exact inclusion. A lower bound on the missed
    middle-sector projection can pay for positive estimated cost. -/
theorem goal_iff :
    IsGreatest {q : ℝ | ∃ ψ : State, Alternating ψ ∧ normalized ψ ∧
        p₁ ψ = 7/54 ∧ p₂ ψ = q} (89/972) ↔
    ∃ x : Input, N x = 1 ∧ P₁ x = 7/54 ∧ Diag x ∧ Ten.Maximal x ∧
      ∃ j : Fin 210, 0 < bladeWeight x (orbitalK x) j ∧ 0 < ‖x j‖^2 ∧
        estimate x (orbitalK x) j ≤ paid x j := by
  constructor
  · intro mx
    obtain ⟨x,n,p,dg,m,j,b,a,h⟩ := upper_iff.mp mx
    exact ⟨x,n,p,dg,m,j,b,a,h.trans (by unfold paid;positivity)⟩
  rintro ⟨x,n,p,dg,m,j,b,a,h⟩
  have hi := corrected x n p dg m j b a h
  have lo := m starState star_data.1.1 star_data.1.2.1
  apply (tensor_iff.trans global_iff.symm).mpr
  refine ⟨⟨x,n,p,by linarith only [lo,star_data.2,hi]⟩,?_⟩
  rintro q ⟨y,ny,py,rfl⟩
  exact (m y ny py).trans (by linarith only [hi])

end Rest
#check Rest.star_member
#print axioms Rest.star_member
#check Rest.corrected
#print axioms Rest.corrected
#check Rest.goal_iff
#print axioms Rest.goal_iff
