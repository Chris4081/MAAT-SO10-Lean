import ProjectionCompatibility.Youla
import ProjectionCompatibility.Compression
namespace FullPf
open Matrix Finset
noncomputable section
variable {K M : Type*} [RCLike K] {h : ℕ}

theorem standard (d : Fin h → ℝ) (F : Matrix (Rows h) (Rows h) K) :
    g (blocks d) F = (∏ i, (d i:K)) * F.det := by
  rw [g, ← factor d F]
  exact pf_square _ _

theorem standard_unit {d : Fin h → ℝ} (hd : ∀ i, 0 < d i) :
    IsUnit (blocks (K:=K) d) := by
  have hn : g (blocks d) (1 : Matrix (Rows h) (Rows h) K) ≠ 0 := by
    rw [standard,det_one,mul_one]
    exact prod_ne_zero_iff.mpr (fun i _ => RCLike.ofReal_ne_zero.mpr (hd i).ne')
  have hh := compression_unit (show (blocks (K:=K) d)ᵀ = -blocks d from model_skew _ _) hn
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  simpa using hh

theorem block_entry (d : Fin h → ℝ) (i j : Fin h) (b c : Bool) :
    blocks (K:=K) d (i,b) (j,c) =
      if i=j ∧ b≠c then (if b then -(d i:K) else (d i:K)) else 0 := by
  cases b <;> cases c <;>
    simp [blocks,model,skew,edge,Matrix.one_apply,mul_ite]
  all_goals split_ifs with h1 <;> simp_all [eq_comm]

theorem block_action {N : Type*} (d : Fin h → ℝ) (B : Matrix (Rows h) N K)
    (i : Fin h) (b : Bool) (j : N) :
    (blocks (K:=K) d * B) (i,b) j =
    (if b then -(d i:K) else (d i:K)) * B (i,!b) j := by
  cases b <;> simp [Matrix.mul_apply, Fintype.sum_prod_type, block_entry,ite_mul]

theorem block_sq (d : Fin h → ℝ) :
    blocks (K:=K) d * (blocks (K:=K) d)ᴴ =
      diagonal (fun i : Rows h => (d i.1:K)^2) := by
  ext ⟨i,b⟩ ⟨j,c⟩
  rw [block_action,conjTranspose_apply,block_entry,diagonal_apply]
  by_cases he : j=i
  · subst j; cases b <;> cases c <;> simp [RCLike.star_def,sq]
  · simp [he,Ne.symm he]

variable [Fintype M] {D : Matrix M M K} {d : Fin h → ℝ} {V : Matrix M (Rows h) K}

theorem Normal.rank (hn : Normal D d V) : D.rank = 2*h := by
  apply le_antisymm hn.size
  have hb := Matrix.rank_of_isUnit _ (standard_unit (K:=K) hn.pos)
  have he := (rank_mul_le_left (Vᴴ * D) Vᴴᵀ).trans (rank_mul_le_right Vᴴ D)
  rw [hn.embed,hb] at he
  simpa [Rows,Nat.mul_comm] using he

theorem Normal.spectrum (hn : Normal D d V) :
    D * Dᴴ = V * diagonal (fun i : Rows h => (d i.1:K)^2) * Vᴴ := by
  have hv : Vᵀ * Vᵀᴴ = 1 := by
    rw [show Vᵀᴴ = Vᴴᵀ from rfl,← transpose_mul,hn.orth,transpose_one]
  rw [hn.eq,factor,conjTranspose_mul,conjTranspose_mul,Matrix.mul_assoc,Matrix.mul_assoc,
    ← Matrix.mul_assoc Vᵀ,hv,Matrix.one_mul,← block_sq]
  simp only [Matrix.mul_assoc]

theorem Normal.singular_pair (hn : Normal D d V) (i : Rows h) :
    (D * Dᴴ) *ᵥ V.col i = (d i.1:K)^2 • V.col i := by
  have hv : Vᴴ *ᵥ V.col i = Pi.single i 1 := by
    ext j
    change (Vᴴ * V) j i = _
    rw [hn.orth,one_apply,Pi.single_apply]
  rw [hn.spectrum,← mulVec_mulVec,hv,← mulVec_mulVec,diagonal_mulVec_single]
  simp [mulVec_single]
  ext j
  change V j i * ((d i.1:K)^2) = ((d i.1:K)^2) * V j i
  exact mul_comm _ _
end
end FullPf
