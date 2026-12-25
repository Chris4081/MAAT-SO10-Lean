import FrameForce
import OrbitGram

noncomputable section
namespace FrameBudget
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single Rest BasisF Finset LinearF Audit
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6500000
set_option maxRecDepth 4500

/-- Ambient Riesz representative of the derivative, restricted to the common tangent. -/
def grad (x : Input) (c : Params) : Field :=
  (InnerProductSpace.toDual ℝ Field).symm ((response x c).comp emb.symm.toLinearMap.toContinuousLinearMap)

theorem gradient (x : Input) (c : Params) (v : Input) :
    ⟪grad x c, emb v⟫_ℝ = response x c v := by
  rw [grad,InnerProductSpace.toDual_symm_apply,ContinuousLinearMap.comp_apply]
  change response x c (emb.symm (emb v)) = _
  rw [LinearEquiv.symm_apply_apply]

theorem determine (z w : Field) (h : ∀ v, ⟪z, emb v⟫_ℝ = ⟪w, emb v⟫_ℝ) : z = w := by
  have t := h (emb.symm (z-w))
  rw [LinearEquiv.apply_symm_apply] at t
  have p := sub_eq_zero.mpr t
  rw [← inner_sub_left,real_inner_self_eq_norm_sq] at p
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp p))

def ambientMap (x : Input) : Params →ₗ[ℝ] Field where
  toFun := grad x
  map_add' c d := by
    apply determine
    intro v
    rw [inner_add_left,gradient,gradient,gradient,map_add,ContinuousLinearMap.add_apply]
  map_smul' t c := by
    apply determine
    intro v
    change ⟪grad x (t • c),emb v⟫_ℝ = ⟪t • grad x c,emb v⟫_ℝ
    rw [gradient,real_inner_smul_left,gradient,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]

def liftMap (x : Input) : Params →ₗ[ℝ] Input :=
  emb.symm.toLinearMap.comp ((tangent x).starProjection.toLinearMap.comp (ambientMap x))

theorem lifted (x : Input) (c : Params) :
    emb (liftMap x c) = (tangent x).starProjection (grad x c) := by
  exact emb.apply_symm_apply _

theorem lift_tan (x : Input) (c : Params) : emb (liftMap x c) ∈ tangent x := by
  rw [lifted,Submodule.starProjection_apply]
  exact Subtype.property _

theorem lift_spec (x : Input) (c : Params) (v : Input) (t : emb v ∈ tangent x) :
    scalar (liftMap x c) v = response x c v := by
  rw [← inner_emb,lifted,proj_test _ _ _ t,gradient]

end FrameBudget
#check FrameBudget.gradient
#print axioms FrameBudget.gradient
#check FrameBudget.determine
#print axioms FrameBudget.determine
#check FrameBudget.lifted
#print axioms FrameBudget.lifted
#check FrameBudget.lift_tan
#print axioms FrameBudget.lift_tan
#check FrameBudget.lift_spec
#print axioms FrameBudget.lift_spec
