import Mass.General
import ProjectionCompatibility.Energy

/-! Free unit-strength pairs with a prescribed block. The two groups have
    no mutual pairing, so this is not a test for fixing half a pair. -/
noncomputable section
namespace PCT.MassTransfer
open Matrix
variable {K I J : Type*} [RCLike K] {n : ℕ}

def join (u v : Fin n → I → K) : Matrix I (FullPf.Rows n) K :=
  Matrix.of fun i p => if p.2 then v p.1 i else u p.1 i

theorem join_alt (u v : Fin n → I → K) :
    join u v * FullPf.blocks (K:=K) (fun _ : Fin n => 1) * (join u v)ᵀ = alt u v := by
  rw [← FullPf.factor]
  ext i j
  simp only [FullPf.model, FullPf.skew, FullPf.edge, join, of_apply, sub_apply,
    transpose_apply, alt_entries, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by simp [mul_comm]

theorem join_mass [Fintype I] (u v : Fin n → I → K) :
    FullPf.mass (join u v) = RCLike.re (gram u v).trace := by
  have hp (s : ℝ) : RCLike.re ((s : K)^2) = s^2 := by
    rw [← RCLike.ofReal_pow, RCLike.ofReal_re]
  simp [FullPf.mass, FullPf.sq, Matrix.trace, gram_entries, join, Fintype.sum_prod_type,
    RCLike.star_def, RCLike.mul_conj, hp, add_comm]

variable [Fintype I] [DecidableEq I]

theorem matrix_iff (W : Matrix I I K) (m : ℝ) (n : ℕ) :
    (∃ Y : Matrix I (FullPf.Rows n) K, Y * FullPf.blocks (K:=K) (fun _ : Fin n => 1) * Yᵀ = W ∧
        FullPf.mass Y = m) ↔
      Wᵀ = -W ∧ W.rank ≤ 2*n ∧ cost W ≤ m ∧ (m = 0 ∨ (Nonempty I ∧ 0 < n)) := by
  rw [← criterion]
  constructor
  · rintro ⟨Y,rfl,rfl⟩
    let u := fun k : Fin n => Y.col (k,false)
    let v := fun k : Fin n => Y.col (k,true)
    have h : join u v = Y := by ext i ⟨k,(_|_)⟩ <;> rfl
    refine ⟨u,v,?_,?_⟩
    · rw [← join_alt, h]
    · rw [← join_mass, h]
  · rintro ⟨u,v,rfl,rfl⟩
    exact ⟨join u v,join_alt _ _,join_mass _ _⟩

/-- Raw target Q = 2(RARᵀ + YJYᵀ) and total squared Frobenius mass M.
A is arbitrary. In particular it can be any skew pairing on the fixed group. -/
theorem fixed_target [Fintype J] (R : Matrix I J K) (A : Matrix J J K)
    (Q : Matrix I I K) (M : ℝ) (n : ℕ) :
    (∃ Y : Matrix I (FullPf.Rows n) K,
        (2 : K) • (R * A * Rᵀ + Y * FullPf.blocks (K:=K) (fun _ : Fin n => 1) * Yᵀ) = Q ∧
        FullPf.mass R + FullPf.mass Y = M) ↔
    let W := (2 : K)⁻¹ • Q - R * A * Rᵀ
    let m := M - FullPf.mass R
    Wᵀ = -W ∧ W.rank ≤ 2*n ∧ cost W ≤ m ∧ (m = 0 ∨ (Nonempty I ∧ 0 < n)) := by
  dsimp only
  rw [← matrix_iff]
  apply exists_congr
  intro Y
  rw [eq_sub_iff_add_eq', eq_sub_iff_add_eq', eq_inv_smul_iff₀ (by norm_num : (2:K) ≠ 0)]

#print axioms matrix_iff
#print axioms fixed_target
end PCT.MassTransfer
