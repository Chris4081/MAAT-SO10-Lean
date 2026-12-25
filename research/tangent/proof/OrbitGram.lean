import OrbitTangent

noncomputable section
namespace FrameBudget
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single Rest BasisF Finset LinearF Audit
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6500000
set_option maxRecDepth 4500

def V (x : Input) : Params →ₗ[ℝ] Input := (fderiv ℝ (shift x) 0).toLinearMap

def Best (x : Input) (w : Input) (d : Params) : Prop :=
  ∀ e : Params, scalar (vel x d) (vel x e) = scalar w (vel x e)

/-- One linear solution of every normal equation. No rank condition. -/
theorem solver (x : Input) : ∃ L : Input →ₗ[ℝ] Params, ∀ w, Best x w (L w) := by
  let W := emb.toLinearMap.comp (V x)
  let P := LinearMap.range W
  obtain ⟨r,hr⟩ := W.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr W.surjective_rangeRestrict)
  refine ⟨r.comp (P.orthogonalProjection.toLinearMap.comp emb.toLinearMap),?_⟩
  intro w e
  have t := LinearMap.congr_fun hr (P.orthogonalProjection (emb w))
  have p : W (r (P.orthogonalProjection (emb w))) = P.starProjection (emb w) :=
    congrArg (fun y : P => y.val) t
  rw [← inner_emb,← inner_emb]
  change ⟪W (r (P.orthogonalProjection (emb w))), W e⟫_ℝ = ⟪emb w, W e⟫_ℝ
  rw [p]
  exact proj_test _ _ _ (show W e ∈ P from ⟨e,rfl⟩)

theorem pythagoras (x w : Input) (d : Params) (fit : Best x w d) (e : Params) :
    N (w - vel x e) = N (w - vel x d) + N (vel x d - vel x e) := by
  have z (u : Params) : ⟪emb (vel x d),emb (vel x u)⟫_ℝ =
      ⟪emb w,emb (vel x u)⟫_ℝ := by rw [inner_emb,inner_emb,fit]
  have h : ⟪emb (w - vel x d),emb (vel x d - vel x e)⟫_ℝ = 0 := by
    rw [map_sub,map_sub,inner_sub_left,inner_sub_right,inner_sub_right,z,z,sub_self]
  have a : w - vel x e = w - vel x d + (vel x d - vel x e) := by abel
  rw [a,← norm_emb,map_add,norm_add_sq_real,h,mul_zero,add_zero,norm_emb,norm_emb]

theorem unique_fit (x w : Input) (d e : Params) (hd : Best x w d) (he : Best x w e) :
    vel x d = vel x e := by
  have f := pythagoras x w d hd e
  have g := pythagoras x w e he d
  rw [←norm_emb (vel x d - vel x e)] at f
  rw [←norm_emb (vel x e - vel x d)] at g
  apply sub_eq_zero.mp
  apply emb.injective
  rw [map_zero,← norm_eq_zero]
  nlinarith only [f,g,sq_nonneg ‖emb (vel x e - vel x d)‖]

theorem norm_diff (u v : Input) :
    N (u-v) = N u - 2*scalar u v + N v := by
  rw [←norm_emb, map_sub, norm_sub_sq_real, norm_emb,norm_emb,inner_emb]

end FrameBudget
#check FrameBudget.solver
#print axioms FrameBudget.solver
#check FrameBudget.pythagoras
#print axioms FrameBudget.pythagoras
#check FrameBudget.unique_fit
#print axioms FrameBudget.unique_fit
#check FrameBudget.norm_diff
#print axioms FrameBudget.norm_diff
