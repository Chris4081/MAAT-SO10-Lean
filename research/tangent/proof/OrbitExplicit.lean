import OrbitGenerator
import OrbitDiff

noncomputable section
namespace FrameBudget
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single Rest BasisF Finset LinearF Audit
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6500000
set_option maxRecDepth 4500

theorem evaluated (x : Input) (c : Params) (u : Input) :
    response x c u = 4*(2*quad x u x (vel x c) + quad x x x (vel u c) + quad x x u (vel x c)) := by
  have a := (force_smooth.differentiable le_rfl (line x u 0)).hasFDerivAt.comp_hasDerivAt 0
    (line_derivative x u)
  have b := a.clm_apply (hasDerivAt_const (0:ℝ) c)
  simp only [Function.comp_def,show line x u 0=x by simp [real_line],map_zero,add_zero] at b
  simp_rw [force_eval,df_mass,line_velocity] at b
  exact b.unique ((quad_diff x u (vel x c) (vel u c)).const_mul 4)

/-- The three terms use a single physical generator, including the adjoint sign. -/
def explicitGrad (x : Input) (c : Params) : Input :=
  (4:ℝ) • (diag x x (vel x c) - vel (diag x x x) c + (2:ℝ) • diag x (vel x c) x)

theorem exact_formula (x : Input) (c : Params) :
    grad x c = emb (explicitGrad x c) := by
  apply determine
  intro u
  rw [gradient,evaluated]
  unfold explicitGrad
  rw [map_smul,map_add,map_sub,map_smul,real_inner_smul_left,inner_add_left,
    inner_sub_left,real_inner_smul_left,inner_emb,inner_emb,inner_emb]
  have s : scalar (vel (diag x x x) c) u = -scalar (diag x x x) (vel u c) := by
    rw [scalar_skew,neg_neg]
  rw [diag_eval,diag_eval,s]
  rw [diag_eval,swap_pairs x (vel x c) x u,swap_last x x (vel x c) u]
  ring

theorem concrete_lift (x : Input) (c : Params) :
    emb (liftMap x c) = (tangent x).starProjection (emb (explicitGrad x c)) := by
  rw [lifted,exact_formula]

end FrameBudget
#check FrameBudget.evaluated
#print axioms FrameBudget.evaluated
#check FrameBudget.exact_formula
#print axioms FrameBudget.exact_formula
#check FrameBudget.concrete_lift
#print axioms FrameBudget.concrete_lift
