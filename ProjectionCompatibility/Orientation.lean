import ProjectionCompatibility.Exact
namespace FullPf
open Matrix Finset
noncomputable section
variable {K : Type*} [RCLike K] {r : ℕ}

theorem det_blocks (d : Fin r → ℝ) :
    (blocks (K:=K) d).det = (∏ i, (d i:K))^2 := by
  let B (i : Fin r) : Matrix Bool Bool K :=
    Matrix.of fun b c => if b ≠ c then (if b then -(d i:K) else (d i:K)) else 0
  have he : blocks (K:=K) d =
      reindex (Equiv.prodComm _ _) (Equiv.prodComm _ _) (blockDiagonal B) := by
    ext ⟨i,b⟩ ⟨j,c⟩
    rw [block_entry]
    change _ = blockDiagonal B (b,i) (c,j)
    by_cases h : i = j
    · subst j;rw [blockDiagonal_apply_eq];simp [B]
    · rw [blockDiagonal_apply_ne B b c h];simp [h]
  rw [he,det_reindex_self,det_blockDiagonal,← prod_pow]
  apply prod_congr rfl
  intro i _
  rw [← det_reindex_self finTwoEquiv.symm (B i),det_fin_two]
  change B i false false * B i true true - B i false true * B i true false = _
  simp [B,pow_two]

theorem pf_sq_det (D : Matrix (Rows r) (Rows r) K) (hD : Dᵀ = -D) : (pf D)^2 = D.det := by
  obtain ⟨d,W,_,_,he,_⟩ := full_normal D hD
  rw [he,factor,pf_congr,det_mul,det_mul,det_transpose,det_blocks]
  have hh : pf (blocks (K:=K) d) = ∏ i, (d i:K) := J_pf _
  rw [hh];ring
end
end FullPf
