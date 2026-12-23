import ProjectionCompatibility.Axis
namespace FullPf
open Matrix Finset
noncomputable section
variable {K M : Type*} [RCLike K] [Fintype M] {D : Matrix M M K}
  {d : ℝ} {x y : M → K}

def blade (d : ℝ) (x y : M → K) : Matrix M M K :=
  (d:K) • (vecMulVec x y - vecMulVec y x)

def rest (D : Matrix M M K) (d : ℝ) (x y : M → K) := D - blade d x y

omit [Fintype M] in
lemma skew_rest (hD : Dᵀ = -D) (d : ℝ) (x y : M → K) :
    (rest D d x y)ᵀ = -rest D d x y := by
  simp only [rest,blade,transpose_sub,transpose_smul,transpose_vecMulVec,hD]
  rw [← neg_sub (vecMulVec x y) (vecMulVec y x),smul_neg]; abel

lemma outer_apply (x y v : M → K) : vecMulVec x y *ᵥ v = (v ⬝ᵥ y) • x := by
  funext i
  simp only [mulVec,vecMulVec_apply,dotProduct,Pi.smul_apply,smul_eq_mul,sum_mul]
  apply Finset.sum_congr rfl
  intros
  ring

lemma rest_apply (D : Matrix M M K) (d : ℝ) (x y v : M → K) :
    rest D d x y *ᵥ v = D *ᵥ v - (d:K) • ((v ⬝ᵥ y) • x - (v ⬝ᵥ x) • y) := by
  rw [rest,sub_mulVec,blade,smul_mulVec,sub_mulVec,outer_apply,outer_apply]

theorem Axis.orthogonal (h : Axis D d x y) (hD : Dᵀ = -D) {v : M → K}
    (hv : D *ᵥ v = 0) : v ⬝ᵥ x = 0 ∧ v ⬝ᵥ y = 0 := by
  have hc : (d:K) ≠ 0 := RCLike.ofReal_ne_zero.mpr h.pos.ne'
  have h1 := skew_dot hD v (star y)
  have h2 := skew_dot hD v (star x)
  rw [h.right,hv,dotProduct_zero,neg_zero,dotProduct_smul,smul_eq_mul] at h1
  rw [h.left,hv,dotProduct_zero,neg_zero,dotProduct_neg,neg_eq_zero,
    dotProduct_smul,smul_eq_mul] at h2
  exact ⟨(mul_eq_zero.mp h1).resolve_left hc,(mul_eq_zero.mp h2).resolve_left hc⟩

theorem Axis.kernel (h : Axis D d x y) (hD : Dᵀ = -D) {v : M → K}
    (hv : D *ᵥ v = 0) : rest D d x y *ᵥ v = 0 := by
  obtain ⟨h1,h2⟩ := h.orthogonal hD hv
  rw [rest_apply,hv,h1,h2];simp

theorem Axis.left_rest (h : Axis D d x y) : rest D d x y *ᵥ star x = 0 := by
  rw [rest_apply,h.left,h.xx,h.xy]; simp

theorem Axis.right_rest (h : Axis D d x y) : rest D d x y *ᵥ star y = 0 := by
  rw [rest_apply,h.right,h.yy,h.yx]; simp

theorem Axis.decrease (h : Axis D d x y) (hD : Dᵀ = -D) : (rest D d x y).rank < D.rank := by
  have ht : LinearMap.ker D.mulVecLin < LinearMap.ker (rest D d x y).mulVecLin := by
    refine lt_of_le_not_ge (fun _ hv => h.kernel hD hv) ?_
    intro hle
    have hz : D *ᵥ star x = 0 := hle (show star x ∈ LinearMap.ker (rest D d x y).mulVecLin
      from h.left_rest)
    have hh := (h.orthogonal hD hz).1
    exact zero_ne_one (hh.symm.trans h.xx)
  have hlt := Submodule.finrank_lt_finrank_of_lt ht
  have h1 := D.mulVecLin.finrank_range_add_finrank_ker
  have h2 := (rest D d x y).mulVecLin.finrank_range_add_finrank_ker
  unfold Matrix.rank
  omega
end
end FullPf
