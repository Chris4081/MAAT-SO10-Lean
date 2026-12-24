import FermionGeometry.Deletion16
import Mathlib.Analysis.InnerProductSpace.Adjoint

noncomputable section
namespace Deletion16
open scoped InnerProductSpace
set_option maxHeartbeats 3200000
variable {E F G H L : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] [FiniteDimensional ℂ G]
    [FiniteDimensional ℂ L]

-- Grades four, five and six. C and D are creation by the same unit vector.
theorem car_projection (C : F →ₗ[ℂ] G) (D : G →ₗ[ℂ] L)
    (car : ∀ z, C (LinearMap.adjoint C z) + LinearMap.adjoint D (D z) = z)
    (nil : ∀ x, D (C x) = 0) (x : F) :
    C (LinearMap.adjoint C (C x)) = C x := by
  simpa only [nil,map_zero,add_zero] using car (C x)

theorem projection_norm (C : F →ₗ[ℂ] G) (proj : ∀ x, C (LinearMap.adjoint C (C x)) = C x)
    (x : F) : ‖LinearMap.adjoint C (C x)‖ = ‖C x‖ := by
  have h : ⟪LinearMap.adjoint C (C x),LinearMap.adjoint C (C x)⟫_ℂ = ⟪C x,C x⟫_ℂ := by
    rw [LinearMap.adjoint_inner_right,proj]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have e : ‖LinearMap.adjoint C (C x)‖^2 = ‖C x‖^2 := by exact_mod_cast h
  exact le_antisymm (le_of_sq_le_sq e.le (norm_nonneg _))
    (le_of_sq_le_sq e.ge (norm_nonneg _))

theorem creation_bound (C : F →ₗ[ℂ] G) (proj : ∀ x, C (LinearMap.adjoint C (C x)) = C x)
    (x : F) : ‖C x‖ ≤ ‖x‖ := by
  have h := norm_inner_le_norm (𝕜 := ℂ) x (LinearMap.adjoint C (C x))
  rw [LinearMap.adjoint_inner_right,inner_self_eq_norm_sq_to_K,norm_pow,
    projection_norm C proj] at h
  change ‖(‖C x‖ : ℂ)‖^2 ≤ _ at h
  rw [Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)] at h
  rcases (norm_nonneg (C x)).eq_or_lt with hz | hp
  · rw [← hz]; exact norm_nonneg _
  · rw [sq] at h
    exact le_of_mul_le_mul_right h hp

section
variable (C : E →ₗ[ℂ] F →ₗ[ℂ] G) (pair : G →ₗ[ℂ] G →ₗ[ℂ] ℂ)
    (vol : H →ₗ[ℂ] E →ₗ[ℂ] ℂ) (V : E →ₗ[ℂ] H) (X : F)
    (proj : ∀ u, ‖u‖=1 → ∀ x, C u (LinearMap.adjoint (C u) (C u x))=C u x)
    (flip : ∀ u v x y, pair (C u x) (C v y)=pair (C u y) (C v x))
    (cap : ∀ p q, ‖pair p q‖ ≤ ‖p‖*‖q‖)
    (norming : ∀ h, ∃ v, ‖v‖=1 ∧ ‖vol h v‖=‖h‖)
    (link : ∀ u v, vol (V u) v=pair (C u X) (C v X))

include proj flip cap norming link

-- Put the projected form on the second leg of the top-degree pairing.
-- This avoids constructing a basis for the complement of the Hodge vector.
omit [FiniteDimensional ℂ E] in
theorem car_pointwise (u : E) (hu : ‖u‖ = 1) : ‖V u‖ ≤ ‖C u X‖^2 := by
  obtain ⟨v,hv,h⟩ := norming (V u)
  let Y := LinearMap.adjoint (C u) (C u X)
  have ex : pair (C u X) (C v X) = pair (C u X) (C v Y) := by
    rw [flip u v X Y,show C u Y = C u X from proj u hu X]
  rw [← h,link,ex,sq]
  exact (cap _ _).trans (mul_le_mul_of_nonneg_left
    ((creation_bound (C v) (proj v hv) Y).trans_eq (projection_norm (C u) (proj u hu) X))
    (norm_nonneg _))

theorem car_trace {e : Fin 4 → E} (orth : Orthonormal ℂ e) :
    (∑ i, ‖V (e i)‖^2) ≤ (∑ i, ‖C (e i) X‖^2)^2/4 := by
  letI := InnerProductSpace.rclikeToReal ℂ E
  letI := InnerProductSpace.rclikeToReal ℂ G
  letI := InnerProductSpace.rclikeToReal ℂ H
  have r : Orthonormal ℝ e := by
    refine ⟨orth.norm_eq_one,fun i j ne => ?_⟩
    change RCLike.re ⟪e i,e j⟫_ℂ = (0:ℝ)
    rw [orth.inner_eq_zero ne,map_zero]
  haveI : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  exact trace_bound ((C.flip X).restrictScalars ℝ) (V.restrictScalars ℝ)
    (car_pointwise C pair vol V X proj flip cap norming link) r
end
end Deletion16
