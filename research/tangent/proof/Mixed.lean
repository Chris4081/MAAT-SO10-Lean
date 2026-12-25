import Minimum
noncomputable section
namespace SevenAudit
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 4800000

def groupVec (x : Input) (j : Fin 210) (c : Mix) (A : Finset Orb) :=
  testColumn x j A (c A) 0

theorem gram_full (x : Input) (j : Fin 210) (c : Mix) (z : ℂ) :
    ‖combined x j c z‖^2 =
    (∑ A ∈ through j, ∑ B ∈ through j, (⟪groupVec x j c A,groupVec x j c B⟫_ℂ).re)
    - 2*(∑ A ∈ through j, (⟪groupVec x j c A,z • bladeForm x j⟫_ℂ).re)
    + ‖z • bladeForm x j‖^2 := by
  let f := groupVec x j c
  have t : ‖∑ A ∈ through j, f A‖^2 =
      ∑ A ∈ through j, ∑ B ∈ through j, (⟪f A,f B⟫_ℂ).re := by
    rw [← inner_self_eq_norm_sq (𝕜:=ℂ),sum_inner]
    change (∑ A ∈ through j, ⟪f A,∑ B ∈ through j, f B⟫_ℂ).re = _
    simp only [inner_sum,Complex.re_sum]
  change ‖(∑ A ∈ through j, f A) - z • bladeForm x j‖^2 = _
  rw [norm_sub_sq (𝕜:=ℂ),t,sum_inner,show ∀ v : ℂ, RCLike.re v = v.re from fun _ => rfl,
    Complex.re_sum]

theorem distance_direct (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (k : ℝ) (s : Slope x k) (j : Fin 210) (c : Mix) (z : ℂ) :
    ‖bladeResidual x k j - combined x j c z‖^2 =
    2*disjointMass x j*bladeSlack x k j
    - 2*(∑ A ∈ through j, output x k j A (c A)).re
    + ((∑ A ∈ through j, ∑ B ∈ through j, (⟪groupVec x j c A,groupVec x j c B⟫_ℂ).re)
    - 2*(∑ A ∈ through j, (⟪groupVec x j c A,z • bladeForm x j⟫_ℂ).re)
    + ‖z • bladeForm x j‖^2) := by
  have e : ⟪bladeResidual x k j,combined x j c z⟫_ℂ =
      ∑ A ∈ through j, output x k j A (c A) := by
    rw [combined,inner_sub_right,inner_sum,inner_smul_right,ortho x n p dg k s,
      mul_zero,sub_zero]
    exact Finset.sum_congr rfl fun A _ => measured x n p dg k s j A (c A) 0
  rw [norm_sub_sq (𝕜:=ℂ),e,bladeDefect x n p dg k s,gram_full]
  rfl

theorem argmin (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (k : ℝ) (s : Slope x k) (j : Fin 210) (c : Mix) (z : ℂ) :
    budgetLeft x k j c z = floorCost x k j ↔ combined x j c z = best x k j := by
  rw [budget_split x n p dg k s]
  constructor
  · intro h
    have d : ‖best x k j - combined x j c z‖^2 = 0 := by linarith only [h]
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp d))).symm
  · intro e
    rw [e,sub_self,norm_zero]
    ring

end SevenAudit
#check SevenAudit.gram_full
#print axioms SevenAudit.gram_full
#check SevenAudit.distance_direct
#print axioms SevenAudit.distance_direct
#check SevenAudit.argmin
#print axioms SevenAudit.argmin
