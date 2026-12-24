import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic
noncomputable section
namespace Spec16
open Module
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1300000
abbrev Six := Fin 4 ⊕ Fin 2
variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

-- Zero singular values are completed within the six-dimensional space.
theorem rectangular (d : finrank ℂ E = 4) (e : finrank ℂ G = 6) (A : E →ₗ[ℂ] G) :
    ∃ (B : OrthonormalBasis (Fin 4) ℂ E) (U : OrthonormalBasis Six ℂ G)
      (l : Fin 4 → ℝ), (∀ i, 0 ≤ l i) ∧ (∀ i, A (B i) = (l i : ℂ) • U (.inl i))
        ∧ Antitone (fun i => ‖A (B i)‖^2) ∧ (∀ x, A x = ∑ i, (B.repr x i * (l i : ℂ)) • U (.inl i)) := by
  let T := (LinearMap.adjoint A).comp A
  have sym : T.IsSymmetric := by
    intro x y
    simp only [T, LinearMap.comp_apply, LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_right]
  let B := sym.eigenvectorBasis d
  let v (i : Fin 4) := A (B i)
  have orth (i j : Fin 4) (h : i ≠ j) : ⟪v i,v j⟫_ℂ = 0 := by
    change ⟪A (B i),A (B j)⟫_ℂ = 0
    rw [← LinearMap.adjoint_inner_left]
    change ⟪T (B i), B j⟫_ℂ = 0
    rw [show T (B i) = (_ : ℂ) • B i from sym.apply_eigenvectorBasis d i,inner_smul_left,
      B.orthonormal.inner_eq_zero h,mul_zero]
  let z : Six → G := Sum.elim (fun i => (‖v i‖ : ℂ)⁻¹ • v i) (fun _ => 0)
  let I : Set Six := {k | ∃ i, k = Sum.inl i ∧ v i ≠ 0}
  have ortho : Orthonormal ℂ (I.restrict z) := by
    constructor
    · rintro ⟨k,i,rfl,hi⟩
      change ‖(‖v i‖ : ℂ)⁻¹ • v i‖ = 1
      rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hi)]
    · rintro ⟨k,i,rfl,hi⟩ ⟨n,j,rfl,hj⟩ ne
      have h : i ≠ j := by
        intro a
        apply ne
        exact Subtype.ext (congrArg Sum.inl a)
      change ⟪(‖v i‖ : ℂ)⁻¹ • v i,(‖v j‖ : ℂ)⁻¹ • v j⟫_ℂ = 0
      rw [inner_smul_left,inner_smul_right,orth i j h,mul_zero,mul_zero]
  obtain ⟨U,hu⟩ := ortho.exists_orthonormalBasis_extension_of_card_eq (by simp [Six,e])
  have r (i : Fin 4) : A (B i) = (‖v i‖ : ℂ) • U (.inl i) := by
    change v i = _
    by_cases h : v i = 0
    · simp [h]
    · rw [hu _ ⟨i,rfl,h⟩]
      change v i = (‖v i‖ : ℂ) • (‖v i‖ : ℂ)⁻¹ • v i
      rw [smul_smul,mul_inv_cancel₀ (by exact_mod_cast norm_ne_zero_iff.mpr h),one_smul]
  refine ⟨B,U,fun i => ‖v i‖,fun _ => norm_nonneg _,r,?_,?_⟩
  · have eq (i : Fin 4) : ‖A (B i)‖^2 = sym.eigenvalues d i := by
      rw [← inner_self_eq_norm_sq (𝕜:=ℂ), ← LinearMap.adjoint_inner_left]
      change RCLike.re ⟪T (B i), B i⟫_ℂ = _
      rw [show T (B i) = (_ : ℂ) • B i from sym.apply_eigenvectorBasis d i, inner_smul_left,
        inner_self_eq_norm_sq_to_K, B.orthonormal.1 i]
      simp
    intro i j hij
    dsimp only
    rw [eq,eq]
    exact sym.eigenvalues_antitone d hij
  intro x
  conv_lhs => rw [← B.sum_repr x, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,r,smul_smul]

end Spec16
