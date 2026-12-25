import JointHessian

noncomputable section
namespace FrameBudget
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single Rest BasisF Finset LinearF Audit
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6500000
set_option maxRecDepth 4500

abbrev Field := EuclideanSpace ℂ (Fin 210)
def emb : Input ≃ₗ[ℝ] Field := (WithLp.linearEquiv 2 ℝ Input).symm

theorem norm_emb (x : Input) : ‖emb x‖ ^ 2 = N x :=
  PiLp.norm_sq_eq_of_L2 _ _

theorem inner_emb (x y : Input) : ⟪emb x, emb y⟫_ℝ = scalar x y := by
  unfold scalar
  rw [real_line,one_smul,← norm_emb,← norm_emb,← norm_emb,map_add,norm_add_sq_real]
  ring

theorem radial_derivative (x z : Input) :
    fderiv ℝ N x z = radial x z := by
  rw [← directional_critical N smooth_n]
  have e : (fun t => N (line x z t)) =
      (fun t : ℝ => N x + t * radial x z + t^2 * N z) := funext (n_line x z)
  rw [e]
  have a := (hasDerivAt_id' (0:ℝ))
  have b := ((a.mul_const (radial x z)).const_add (N x)).add ((a.pow 2).mul_const (N z))
  simpa using b.deriv

def tangent (x : Input) : Submodule ℝ Field :=
  LinearMap.ker ((fderiv ℝ N x).toLinearMap.comp emb.symm.toLinearMap) ⊓
  LinearMap.ker ((fderiv ℝ level x).toLinearMap.comp emb.symm.toLinearMap)

theorem mem_tan (x w : Input) :
    emb w ∈ tangent x ↔ radial x w = 0 ∧ normalResponse x w = 0 := by
  change (fderiv ℝ N x (emb.symm (emb w)) = 0 ∧
    fderiv ℝ level x (emb.symm (emb w)) = 0) ↔ _
  rw [LinearEquiv.symm_apply_apply,radial_derivative,← directional_critical level smooth_level]
  rfl

theorem invariant_diff (x : Input) (c : Params) (f : Input → ℝ)
    (smooth : ContDiff ℝ 1 f) (const : ∀ a, f (shift x a) = f x) :
    fderiv ℝ f x (vel x c) = 0 := by
  have v : HasDerivAt (fun t : ℝ => shift x (t • c)) (vel x c) 0 := by
    simpa only [one_smul] using shift_path x c 1
  have h := (smooth.differentiable le_rfl (shift x ((0:ℝ) • c))).hasFDerivAt.comp_hasDerivAt 0 v
  simp only [Function.comp_def,zero_smul,shift_zero,const] at h
  exact h.unique (hasDerivAt_const _ _)

theorem vel_tan (x : Input) (c : Params) : emb (vel x c) ∈ tangent x := by
  rw [mem_tan,← radial_derivative,normalResponse,directional_critical level smooth_level]
  refine ⟨invariant_diff x c N smooth_n (fun a => Cut16.norm_preserved _ (frame_ok a) _),
    invariant_diff x c level smooth_level ?_⟩
  intro a
  unfold level shift
  have hn : N (Cut16.move (frame a) x) = N x := Cut16.norm_preserved _ (frame_ok a) x
  rw [hn,S_purity,S_purity,(Cut16.unchanged _ (frame_ok a) _).1]

theorem proj_test (P : Submodule ℝ Field) (v w : Field) (h : w ∈ P) :
    ⟪P.starProjection v, w⟫_ℝ = ⟪v, w⟫_ℝ := by
  have a : ⟪w, v - P.starProjection v⟫_ℝ = 0 :=
    (Submodule.sub_starProjection_mem_orthogonal (K:=P) v) w h
  rw [real_inner_comm,inner_sub_left] at a
  exact (sub_eq_zero.mp a).symm

end FrameBudget
#check FrameBudget.norm_emb
#print axioms FrameBudget.norm_emb
#check FrameBudget.inner_emb
#print axioms FrameBudget.inner_emb
#check FrameBudget.radial_derivative
#print axioms FrameBudget.radial_derivative
#check FrameBudget.mem_tan
#print axioms FrameBudget.mem_tan
#check FrameBudget.invariant_diff
#print axioms FrameBudget.invariant_diff
#check FrameBudget.vel_tan
#print axioms FrameBudget.vel_tan
#check FrameBudget.proj_test
#print axioms FrameBudget.proj_test
