import Mathlib
/-! Construction of an actual two-dimensional reducing pair. -/
namespace FullPf
open Matrix
open scoped ComplexOrder
noncomputable section
variable {K M : Type*} [RCLike K] [Fintype M] {D : Matrix M M K}

theorem skew_vec (hD : Dᵀ = -D) (x : M → K) : x ᵥ* D = -(D *ᵥ x) := by
  rw [← mulVec_transpose,hD,neg_mulVec]

theorem skew_dot (hD : Dᵀ = -D) (x y : M → K) : x ⬝ᵥ (D *ᵥ y) = -(y ⬝ᵥ (D *ᵥ x)) := by
  rw [dotProduct_mulVec,skew_vec hD,neg_dotProduct,dotProduct_comm]

theorem skew_self (hD : Dᵀ = -D) (x : M → K) : x ⬝ᵥ (D *ᵥ x) = 0 := by
  have he := skew_dot hD x x
  exact (mul_eq_zero.mp (show (2:K)*(x ⬝ᵥ (D *ᵥ x)) = 0 by
    rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp he)).resolve_left (by norm_num)

theorem positive_axis (h : D ≠ 0) :
    ∃ (d : ℝ) (x : M → K), 0 < d ∧ star x ⬝ᵥ x = 1 ∧
      D *ᵥ (Dᴴ *ᵥ x) = (d:K)^2 • x := by
  classical
  have hp := Matrix.posSemidef_self_mul_conjTranspose D
  let H := hp.isHermitian
  have hn : H.eigenvalues ≠ 0 :=
    fun e => h (Matrix.self_mul_conjTranspose_eq_zero.mp (H.eigenvalues_eq_zero_iff.mp e))
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  have he : 0 < H.eigenvalues i := lt_of_le_of_ne (hp.eigenvalues_nonneg i) hi.symm
  refine ⟨√(H.eigenvalues i),WithLp.ofLp (H.eigenvectorBasis i),Real.sqrt_pos.mpr he,?_,?_⟩
  · rw [dotProduct_comm,← EuclideanSpace.inner_eq_star_dotProduct,inner_self_eq_norm_sq_to_K,
      H.eigenvectorBasis.orthonormal.1]
    simp
  · rw [mulVec_mulVec,H.mulVec_eigenvectorBasis,← RCLike.ofReal_pow,Real.sq_sqrt he.le,
      RCLike.real_smul_eq_coe_smul (K := K)]

structure Axis (D : Matrix M M K) (d : ℝ) (x y : M → K) : Prop where
  pos : 0 < d
  xx : star x ⬝ᵥ x = 1
  xy : star x ⬝ᵥ y = 0
  yx : star y ⬝ᵥ x = 0
  yy : star y ⬝ᵥ y = 1
  left : D *ᵥ star x = -((d:K) • y)
  right : D *ᵥ star y = (d:K) • x

theorem axis (hD : Dᵀ = -D) (h : D ≠ 0) :
    ∃ (d : ℝ) (x y : M → K), Axis D d x y := by
  obtain ⟨d,x,hd,hx,he⟩ := positive_axis h
  have hc : (d:K) ≠ 0 := RCLike.ofReal_ne_zero.mpr hd.ne'
  let y := -((d:K)⁻¹ • (D *ᵥ star x))
  have hl : D *ᵥ star x = -((d:K) • y) := by
    simp [y,smul_inv_smul₀ hc]
  have hr : D *ᵥ star y = (d:K) • x := by
    have hh : star (D *ᵥ star x) = -(Dᴴ *ᵥ x) := by
      rw [mulVec_conjTranspose,skew_vec hD,star_neg,neg_neg]
    unfold y
    rw [star_neg,star_smul,hh,smul_neg,neg_neg,star_inv₀,RCLike.star_def,RCLike.conj_ofReal,
      mulVec_smul,he,smul_smul]
    congr 1
    field_simp
  have hxy : star x ⬝ᵥ y = 0 := by
    rw [show y = -((d:K)⁻¹ • (D *ᵥ star x)) from rfl,
      dotProduct_neg,dotProduct_smul,skew_self hD,smul_zero,neg_zero]
  have hyx : star y ⬝ᵥ x = 0 := by rw [star_dotProduct,hxy,star_zero]
  have hy : star y ⬝ᵥ y = 1 := by
    have ht := skew_dot hD (star x) (star y)
    rw [hr,hl,dotProduct_neg,neg_neg,dotProduct_smul,hx,dotProduct_smul] at ht
    exact mul_left_cancel₀ hc ht.symm
  exact ⟨d,x,y,hd,hx,hxy,hyx,hy,hl,hr⟩
end
end FullPf
