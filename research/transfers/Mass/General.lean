import ProjectionCompatibility.Mass
import ProjectionCompatibility.Blocks

/-!
A closed exact-mass test on arbitrary finite row spaces over ℝ or ℂ.
The alternating target is W = ∑(uvᵀ − vuᵀ), with no factor of two.
The right-hand side of 'criterion' needs neither auxiliary columns nor a Gram matrix.
-/
noncomputable section
namespace PCT.MassTransfer
open Matrix
open scoped MatrixOrder ComplexOrder
variable {K I J : Type*} [RCLike K] {n h : ℕ}

section
variable [Fintype I]

/-- The trace norm, including the zero singular values. -/
def cost [DecidableEq I] (W : Matrix I I K) : ℝ :=
  RCLike.re (CFC.sqrt (W * Wᴴ)).trace

/-- Alternating products transform by a **transpose**, even over ℂ. -/
theorem move_alt (B : Matrix J I K) (u v : Fin n → I → K) :
    alt (fun k => B *ᵥ u k) (fun k => B *ᵥ v k) = B * alt u v * Bᵀ := by
  simp only [alt, alt1, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_vecMulVec, vecMulVec_mul, vecMul_transpose]

/-- Gram matrices transform by the **adjoint** of the same matrix. -/
theorem move_gram (B : Matrix J I K) (u v : Fin n → I → K) :
    gram (fun k => B *ᵥ u k) (fun k => B *ᵥ v k) = B * gram u v * Bᴴ := by
  simp only [gram, gram1, outer, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_add,
    Matrix.add_mul, Matrix.mul_vecMulVec, vecMulVec_mul, Matrix.star_mulVec]

theorem gram_psd (u v : Fin n → I → K) : (gram u v).PosSemidef := by
  have H := (necessary _ u v).1
  exact H.submatrix Sum.inl

omit [Fintype I] in
theorem alternating_target (u v : Fin n → I → K) : (alt u v)ᵀ = -alt u v := by
  ext i j
  simp only [transpose_apply, neg_apply, alt_entries, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- A rectangular frame only sees its range. The trace lost is nonnegative. -/
theorem compress_trace [Fintype J] [DecidableEq J] {B : Matrix I J K}
    (iso : Bᴴ * B = 1) {A : Matrix I I K} (ha : A.PosSemidef) :
    RCLike.re (Bᴴ * A * B).trace ≤ RCLike.re A.trace := by
  classical
  let P := (1 : Matrix I I K) - B * Bᴴ
  have proj : Pᴴ * P = P := by
    dsimp [P]
    rw [conjTranspose_sub, conjTranspose_one, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
      ← Matrix.mul_assoc, Matrix.mul_assoc B Bᴴ, iso, Matrix.mul_one, sub_self, sub_zero]
  have H := RCLike.nonneg_iff.mp (ha.mul_mul_conjTranspose_same P).trace_nonneg
  rw [trace_mul_cycle, proj] at H
  unfold P at H
  rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, ← trace_mul_cycle Bᴴ A B, map_sub] at H
  exact sub_nonneg.mp H.1

variable [DecidableEq I] {W : Matrix I I K} {d : Fin h → ℝ}
    {V : Matrix I (FullPf.Rows h) K}

/-- Each active canonical strength occurs twice in the trace norm. -/
theorem cost_normal (N : FullPf.Normal W d V) : cost W = ∑ i, 2 * d i := by
  let D := diagonal (fun i : FullPf.Rows h => (d i.1 : K))
  have hd : D.PosSemidef := PosSemidef.diagonal fun i =>
    RCLike.ofReal_nonneg.mpr (N.pos i.1).le
  have sq : (V * D * Vᴴ)^2 = W * Wᴴ := by
    rw [N.spectrum, pow_two, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ,
      ← Matrix.mul_assoc Vᴴ, N.orth, Matrix.one_mul, ← Matrix.mul_assoc,
      Matrix.mul_assoc V D D]
    simp only [D, diagonal_mul_diagonal, pow_two]
  unfold cost
  rw [← sq, CFC.sqrt_sq _ (hd.mul_mul_conjTranspose_same V).nonneg,
    trace_mul_cycle, N.orth, Matrix.one_mul, trace_diagonal, map_sum,
    Fintype.sum_prod_type]
  simp [two_mul]

/-- The nonzero pairs in the Youla frame relabel the canonical row indices. -/
def labels (h : ℕ) : Rows h Empty ≃ FullPf.Rows h where
  toFun := Sum.elim (Sum.elim (fun i => (i,false)) (fun i => (i,true))) Empty.elim
  invFun := fun p => if p.2 then .inl (.inr p.1) else .inl (.inl p.1)
  left_inv := by rintro ((i|i)|i) <;> first | rfl | cases i
  right_inv := by rintro ⟨i,(_|_)⟩ <;> rfl

def frame (V : Matrix I (FullPf.Rows h) K) : Matrix I (Rows h Empty) K :=
  V.submatrix id (labels h)

omit [DecidableEq I] in
theorem frame_orth (N : FullPf.Normal W d V) : (frame V)ᴴ * frame V = 1 := by
  ext i j
  rw [Matrix.one_apply]
  change (Vᴴ * V) (labels h i) (labels h j) = _
  rw [N.orth, Matrix.one_apply]
  simp

theorem canonical_blocks (K : Type*) [RCLike K] (d : Fin h → ℝ) :
    canonical K Empty (fun i => 2 * d i) =
      (FullPf.blocks d).submatrix (labels h) (labels h) := by
  have half (i : Fin h) : (((2 * d i : ℝ) : K) / 2) = (d i : K) := by
    push_cast
    ring
  ext ((i|i)|i) ((j|j)|j) <;> try contradiction
  all_goals simp only [canonical, half]
  all_goals simp [labels, FullPf.block_entry, diagonal_apply]

omit [DecidableEq I] in
theorem frame_pull (N : FullPf.Normal W d V) :
    (frame V)ᴴ * W * (frame V)ᴴᵀ = canonical K Empty (fun i => 2 * d i) := by
  rw [canonical_blocks, ← N.embed]
  rfl

omit [DecidableEq I] in
theorem frame_push (N : FullPf.Normal W d V) :
    frame V * canonical K Empty (fun i => 2 * d i) * (frame V)ᵀ = W := by
  rw [canonical_blocks, N.eq, FullPf.factor]
  ext i j
  simp only [Matrix.mul_apply, transpose_apply, frame, submatrix_apply, id_eq]
  rw [← Equiv.sum_comp (labels h) (fun k => (∑ l, V i l * FullPf.blocks d l k) * V j k)]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Equiv.sum_comp (labels h) (fun l => V i l * FullPf.blocks d l (labels h k))]

/-- For nonzero targets we can transfer *both* directions of the canonical result.
Pullback may lower the mass. Pushforward preserves it exactly. -/
theorem normal_iff [NeZero h] (N : FullPf.Normal W d V) (m : ℝ) (n : ℕ) :
    (∃ u v : Fin n → I → K, alt u v = W ∧ RCLike.re (gram u v).trace = m) ↔
      W.rank ≤ 2*n ∧ cost W ≤ m := by
  have pos (i : Fin h) : 0 < 2 * d i := mul_pos (by norm_num) (N.pos i)
  rw [N.rank, cost_normal N]
  constructor
  · rintro ⟨u,v,hw,rfl⟩
    have H := frame_pull N
    rw [← hw, ← move_alt] at H
    refine ⟨Nat.mul_le_mul_left 2 (capacity _ pos _ _ H), ?_⟩
    have C := cost_canonical _ _ _ H
    rw [move_gram, conjTranspose_conjTranspose] at C
    exact C.trans (compress_trace (frame_orth N) (gram_psd u v))
  · rintro ⟨hn,hm⟩
    obtain ⟨u,v,hu,hv⟩ := (canonical_iff K Empty _ pos m n).mpr ⟨by omega,hm⟩
    refine ⟨fun j => frame V *ᵥ u j, fun j => frame V *ᵥ v j, ?_, ?_⟩
    · rw [move_alt, hu, frame_push N]
    · rw [move_gram, trace_mul_cycle, frame_orth N, Matrix.one_mul, hv]

theorem cost_zero : cost (0 : Matrix I I K) = 0 := by
  simp [cost]

/-- The nonzero-target version has no dimension or row-parity restriction. -/
theorem nonzero_iff (W : Matrix I I K) (hw : Wᵀ = -W) (hne : W ≠ 0) (m : ℝ) (n : ℕ) :
    (∃ u v : Fin n → I → K, alt u v = W ∧ RCLike.re (gram u v).trace = m) ↔
      W.rank ≤ 2*n ∧ cost W ≤ m := by
  obtain ⟨h,d,V,N⟩ := FullPf.youla W hw
  haveI : NeZero h := by
    constructor
    intro he
    subst h
    apply hne
    rw [N.eq]
    ext i j
    simp [FullPf.model, FullPf.skew, FullPf.edge]
  exact normal_iff N m n

omit [DecidableEq I] in
theorem zero_iff (K I : Type*) [RCLike K] [Fintype I] (m : ℝ) (n : ℕ) :
    (∃ u v : Fin n → I → K, alt u v = 0 ∧ RCLike.re (gram u v).trace = m) ↔
      0 ≤ m ∧ (m = 0 ∨ (Nonempty I ∧ 0 < n)) := by
  constructor
  · rintro ⟨u,v,_,rfl⟩
    refine ⟨(RCLike.nonneg_iff.mp (gram_psd u v).trace_nonneg).1,?_⟩
    rcases isEmpty_or_nonempty I with hi|hi
    · left; simp [Matrix.trace]
    cases n with
    | zero => left; simp [gram]
    | succ n => exact Or.inr ⟨hi,Nat.succ_pos n⟩
  · rintro ⟨hm,rfl|⟨hi,hn⟩⟩
    · refine ⟨0,0,?_,?_⟩
      · ext i j; simp [alt_entries]
      · simp [Matrix.trace,gram_entries]
    · haveI : NeZero n := ⟨hn.ne'⟩
      exact (zero_target K I m n).mpr hm

/-- A closed criterion for all real or complex matrices, all masses and pair counts.
The final clause is essential when the available array has no entries. -/
theorem criterion (W : Matrix I I K) (m : ℝ) (n : ℕ) :
    (∃ u v : Fin n → I → K, alt u v = W ∧ RCLike.re (gram u v).trace = m) ↔
      Wᵀ = -W ∧ W.rank ≤ 2*n ∧ cost W ≤ m ∧ (m = 0 ∨ (Nonempty I ∧ 0 < n)) := by
  by_cases hz : W = 0
  · subst W
    simp [zero_iff, cost_zero]
  constructor
  · rintro ⟨u,v,rfl,rfl⟩
    have h := alternating_target u v
    obtain ⟨hr,hc⟩ := (nonzero_iff _ h hz (RCLike.re (gram u v).trace) n).mp ⟨u,v,rfl,rfl⟩
    refine ⟨h,hr,hc,Or.inr ⟨?_,?_⟩⟩
    · by_contra! hI
      apply hz; ext i; exact isEmptyElim i
    · by_contra! h0
      have he := Nat.eq_zero_of_le_zero h0
      subst n
      simp [alt] at hz
  · rintro ⟨hw,hr,hc,_⟩
    exact (nonzero_iff W hw hz m n).mpr ⟨hr,hc⟩

/-- Eliminate the auxiliary Gram matrix in the original positive-block formulation. -/
theorem eliminate_gram (W : Matrix I I K) (m : ℝ) (n : ℕ) :
    (∃ A : Matrix I I K, (blk A W).PosSemidef ∧ (blk A W).rank ≤ 2*n ∧
        RCLike.re A.trace = m) ↔
      Wᵀ = -W ∧ W.rank ≤ 2*n ∧ cost W ≤ m ∧ (m = 0 ∨ (Nonempty I ∧ 0 < n)) := by
  rw [← mass_lift, criterion]

end
#print axioms cost_normal
#print axioms normal_iff
#print axioms criterion
#print axioms eliminate_gram
end PCT.MassTransfer
