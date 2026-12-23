import ProjectionCompatibility.Cof
namespace FullPf
open Matrix Finset
open scoped ComplexOrder
noncomputable section
variable {K M : Type*} [RCLike K] [Fintype M] {r : ℕ}

theorem diagonalize (F : Matrix (Rows r) M K) :
    ∃ (A : Matrix (Rows r) (Rows r) K) (x : Rows r → ℝ),
      Aᴴ * A = 1 ∧ (A * F) * (A * F)ᴴ = diagonal (fun i => (x i:K)) := by
  let H := (Matrix.posSemidef_self_mul_conjTranspose F).isHermitian
  let W : Matrix (Rows r) (Rows r) K := H.eigenvectorUnitary
  have hw : Wᴴ * W = 1 := H.eigenvectorUnitary.property.1
  refine ⟨Wᴴ,H.eigenvalues,?_,?_⟩
  · rw [conjTranspose_conjTranspose,Matrix.mul_eq_one_comm]; exact hw
  · rw [conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc,
      Matrix.mul_assoc Wᴴ F]
    exact H.star_mul_self_mul_eq_diagonal

theorem row_masses {F : Matrix (Rows r) M K} {x : Rows r → ℝ}
    (hx : F * Fᴴ = diagonal (fun i => (x i:K))) (i : Rows r) : sq (F i) = x i := by
  apply RCLike.ofReal_injective (K:=K)
  rw [sq_cast,dotProduct_comm]
  change (F * Fᴴ) i i = _
  rw [hx,diagonal_apply_eq]

theorem row_positive {F : Matrix (Rows r) M K} {D : Matrix M M K}
    (hg : g D F ≠ 0) (i : Rows r) : 0 < sq (F i) := by
  have hl : LinearIndependent K (fun j => F j) := by
    by_contra hn
    exact hg (g_dependent D F hn)
  obtain ⟨j,hj⟩ := Function.ne_iff.mp (hl.ne_zero i)
  apply sum_pos' (fun _ _ => sq_nonneg _)
  exact ⟨j,mem_univ _,pow_pos (norm_pos_iff.mpr hj) _⟩

def dil (K : Type*) [RCLike K] (x : Rows r → ℝ) : Matrix (Rows r) (Rows r) K :=
  diagonal (fun i => (√(x i):K))

theorem split_rows {F : Matrix (Rows r) M K} {x : Rows r → ℝ}
    (hx : F * Fᴴ = diagonal (fun i => (x i:K))) (hp : ∀ i, 0 < x i) :
    ∃ U : Matrix (Rows r) M K, U * Uᴴ = 1 ∧ dil K x * U = F := by
  let w (i) := (√(x i):K)
  have hw (i) : w i ≠ 0 := by
    unfold w; exact_mod_cast (Real.sqrt_pos.mpr (hp i)).ne'
  let B := diagonal (fun i => (w i)⁻¹)
  have hb : Bᴴ = B := by simp [B,w]
  refine ⟨B * F,?_,?_⟩
  · rw [conjTranspose_mul,hb,← Matrix.mul_assoc,Matrix.mul_assoc B F,hx]
    unfold B
    rw [diagonal_mul_diagonal,diagonal_mul_diagonal,← diagonal_one]
    congr 1; funext i
    have he : (x i:K) = w i ^ 2 := by
      unfold w; exact_mod_cast (Real.sq_sqrt (hp i).le).symm
    rw [he]; field_simp [hw i]
  · have hi : dil K x * B = 1 := by
      change diagonal w * diagonal _ = _
      rw [diagonal_mul_diagonal,← diagonal_one]
      congr 1; funext i; exact mul_inv_cancel₀ (hw i)
    rw [← Matrix.mul_assoc,hi,Matrix.one_mul]

theorem dil_norm (x : Rows r → ℝ) (hp : ∀ i, 0 < x i) :
    ‖(dil K x).det‖^2 = ∏ i, x i := by
  rw [dil,det_diagonal,norm_prod,← prod_pow]
  apply prod_congr rfl
  intro i _
  simp [Real.sq_sqrt (hp i).le]

variable [DecidableEq M]
theorem dil_cof (D : Matrix M M K) (U : Matrix (Rows r) M K) (x : Rows r → ℝ)
    (hp : ∀ i, 0 < x i) :
    mass (cof D (dil K x * U)) = (∏ i, x i) * ∑ i, sq (cof D U i) * (1/x i) := by
  rw [mass,mul_sum]
  apply sum_congr rfl
  intro i _
  have he : (√(x i):K) • cof D (dil K x * U) i = (dil K x).det • cof D U i := by
    have h := congrArg (fun A => A i) (cof_change D U (dil K x))
    funext j
    simpa [dil,diagonal_mul] using congrFun h j
  have h := congrArg sq he
  rw [sq_smul,sq_smul,dil_norm x hp] at h
  simp [Real.sq_sqrt (hp i).le] at h
  have hi := hp i
  field_simp
  linarith
end
end FullPf
