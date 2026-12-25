import FrameForce

noncomputable section
namespace FrameBudget
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single Rest BasisF Finset LinearF Audit
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6500000
set_option maxRecDepth 4500

open scoped Matrix Matrix.Norms.Operator
open NormedSpace

theorem exp_at (A : Mat) :
    HasDerivAt (fun t : ℝ => exp ℝ (t • A)) A 0 := by
  simpa only [zero_smul,exp_zero,mul_one] using hasDerivAt_exp_smul_const' A (0:ℝ)

theorem ordered (x : Input) (c : Params) (U : Mat) :
    force (Cut16.move U x) c = fderiv ℝ (ambient x) U (gen c * U) := by
  have a := ((smooth_total (Cut16.move U x)).differentiable (by norm_num)
    ((0:ℝ) • c)).hasFDerivAt.comp_hasDerivAt 0 (curve c 0)
  have b := ((ambient_smooth x).differentiable (by norm_num)
    (exp ℝ ((0:ℝ) • gen c) * U)).hasFDerivAt.comp_hasDerivAt 0 ((exp_at (gen c)).mul_const U)
  simp only [Function.comp_def,← Orbit89.move_comp,chart,zero_smul,objectiveF] at a
  simp only [Function.comp_def,zero_smul,exp_zero,one_mul] at b
  exact a.unique b

theorem tangent_force (x : Input) (c d : Params) :
    HasDerivAt (fun t : ℝ => force (shift x (t • d)) c)
      (response x c (vel x d)) 0 := by
  have a := (force_smooth.differentiable le_rfl (shift x ((0:ℝ) • d))).hasFDerivAt.comp_hasDerivAt 0
    (path_vel x d)
  simpa only [Function.comp_def,zero_smul,shift_zero,map_zero,add_zero] using
    a.clm_apply (hasDerivAt_const (0:ℝ) c)

theorem same_direction (x : Input) (c : Params) (t : ℝ) :
    force (shift x (t • c)) c = fderiv ℝ (objectiveF x) (t • c) c := by
  rw [shift,chart,ordered]
  have a := ((smooth_total x).differentiable (by norm_num) (t • c)).hasFDerivAt.comp_hasDerivAt t
    (curve c t)
  have b := ((ambient_smooth x).differentiable (by norm_num) (exp ℝ (t • gen c))).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_exp_smul_const' (gen c) t)
  have eq : (fun s : ℝ => ambient x (exp ℝ (s • gen c))) = (fun s : ℝ => objectiveF x (s • c)) := by
    funext s
    rw [objectiveF,chart]; rfl
  rw [Function.comp_def,eq] at b
  rw [Function.comp_def] at a
  exact b.unique a

theorem diagonal (x : Input) (c : Params) :
    response x c (vel x c) = orbitH x c c := by
  have h := tangent_force x c c
  simp_rw [same_direction] at h
  have sm : ContDiff ℝ 1 (fderiv ℝ (objectiveF x)) := (smooth_total x).fderiv_right (by norm_num)
  have a := (sm.differentiable le_rfl ((0:ℝ) • c)).hasFDerivAt.comp_hasDerivAt 0 (curve c 0)
  have b := a.clm_apply (hasDerivAt_const (0:ℝ) c)
  simp only [Function.comp_def,zero_smul,map_zero,add_zero] at b
  exact h.unique b

end FrameBudget
#check FrameBudget.exp_at
#print axioms FrameBudget.exp_at
#check FrameBudget.ordered
#print axioms FrameBudget.ordered
#check FrameBudget.tangent_force
#print axioms FrameBudget.tangent_force
#check FrameBudget.same_direction
#print axioms FrameBudget.same_direction
#check FrameBudget.diagonal
#print axioms FrameBudget.diagonal
