import ProjectionCompatibility.Gram
import ProjectionCompatibility.Estimates

/-! Exact fixed-mass completion in canonical row coordinates.
FullPf.youla proves the normal form separately. Transport to this row type is not bundled here. -/
noncomputable section
namespace PCT
open Matrix
open scoped ComplexOrder
variable {K I T : Type*} [RCLike K]
variable {n h : ℕ}

theorem mass_lift [Fintype I] (W : Matrix I I K) (m : ℝ) (n : ℕ) :
    (∃ u v : Fin n → I → K, alt u v = W ∧ RCLike.re (gram u v).trace = m) ↔
    ∃ A : Matrix I I K, (blk A W).PosSemidef ∧ (blk A W).rank ≤ 2*n ∧
        RCLike.re A.trace = m := by
  constructor
  · rintro ⟨u,v,rfl,hm⟩
    exact ⟨gram u v,(necessary n u v).1,(necessary n u v).2,hm⟩
  · rintro ⟨A,hp,hr,hm⟩
    obtain ⟨u,v,rfl,rfl⟩ := (gram_iff n A W).mpr ⟨hp,hr⟩
    exact ⟨u,v,rfl,hm⟩

lemma subrank {J : Type*} [Fintype I] [Fintype J] (M : Matrix I I K) (f g : J → I) :
    (M.submatrix f g).rank ≤ M.rank := by
  let N := M.submatrix f (Equiv.refl I)
  have he : (M.submatrix f g)ᴴ = Nᴴ.submatrix g (Equiv.refl J) := rfl
  rw [← rank_conjTranspose, he]
  exact (rank_submatrix_le _ _ _).trans ((rank_conjTranspose N).le.trans
    (rank_submatrix_le _ _ _))

lemma cost_entry (x y : K) :
    2 * RCLike.re (x*y) ≤ RCLike.re (x*star x) + RCLike.re (y*star y) := by
  simp [RCLike.star_def,RCLike.mul_re]
  nlinarith only [sq_nonneg (RCLike.re x - RCLike.re y),
    sq_nonneg (RCLike.im x + RCLike.im y)]

lemma cost_rows (u v : Fin n → I → K) (i j : I) :
    2*RCLike.re (alt u v i j) ≤ RCLike.re (gram u v i i) + RCLike.re (gram u v j j) := by
  rw [alt_entries, gram_entries, gram_entries, map_sum, map_sum, map_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k _
  have hx := cost_entry (u k i) (v k j)
  have hy := cost_entry (-(v k i)) (u k j)
  simp only [neg_mul, star_neg, mul_neg, neg_neg, map_neg, map_sub, map_add] at hy ⊢
  linarith

abbrev Rows (h : ℕ) (T : Type*) := (Fin h ⊕ Fin h) ⊕ T

def canonical (K T : Type*) [RCLike K] (s : Fin h → ℝ) :
    Matrix (Rows h T) (Rows h T) K :=
  let D := diagonal (fun i => (s i : K)/2)
  fromBlocks (fromBlocks 0 D (-D) 0) 0 0 0

variable [Fintype T]

lemma capacity (s : Fin h → ℝ) (hs : ∀ i, 0 < s i)
    (u v : Fin n → Rows h T → K) (he : alt u v = canonical K T s) : h ≤ n := by
  classical
  have H := (necessary _ u v).2
  rw [he] at H
  let f : Fin h ⊕ Fin h → Rows h T ⊕ Rows h T := fun i => Sum.inl (Sum.inl i)
  let g : Fin h ⊕ Fin h → Rows h T ⊕ Rows h T :=
    fun i => Sum.inr (Sum.inl (Sum.swap i))
  let t : Fin h ⊕ Fin h → K := Sum.elim (fun i => (s i : K)/2) (fun i => -((s i : K)/2))
  have ht : ∀ i, t i ≠ 0 := by
    rintro (i|i) <;> simp [t, (hs i).ne']
  have hd : (blk (gram u v) (canonical K T s)).submatrix f g = diagonal t := by
    ext (i|i) (j|j) <;> by_cases hij : i = j <;>
      simp [f,g,blk,canonical,t,hij]
  have hr := (subrank _ f g).trans H
  rw [hd, rank_of_isUnit _ (isUnit_diagonal.mpr (Pi.isUnit_iff.mpr
    (fun i => isUnit_iff_ne_zero.mpr (ht i))))] at hr
  simp only [Fintype.card_sum,Fintype.card_fin] at hr
  omega

lemma cost_canonical (s : Fin h → ℝ) (u v : Fin n → Rows h T → K)
    (he : alt u v = canonical K T s) : ∑ i, s i ≤ RCLike.re (gram u v).trace := by
  let G := gram u v
  have hc (i : Fin h) : s i ≤ RCLike.re (G (.inl (.inl i)) (.inl (.inl i))) +
      RCLike.re (G (.inl (.inr i)) (.inl (.inr i))) := by
    have hh := cost_rows u v (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inr i))
    rw [he] at hh
    have hc : ((s i : K)/2) = ((s i/2 : ℝ) : K) := by push_cast; rfl
    simp only [canonical, fromBlocks_apply₁₁, fromBlocks_apply₁₂, diagonal_apply_eq, hc,
      RCLike.ofReal_re] at hh
    unfold G
    linarith
  have hz (t : T) : 0 ≤ RCLike.re (G (.inr t) (.inr t)) := by
    have hh := cost_rows u v (Sum.inr t) (Sum.inr t)
    rw [he] at hh
    simp [canonical] at hh
    unfold G
    linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hc i)
  rw [Finset.sum_add_distrib] at hsum
  rw [Matrix.trace, Fintype.sum_sum_type, Fintype.sum_sum_type, map_add, map_add,
    map_sum, map_sum, map_sum]
  exact hsum.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hz i))

def lhs (K T : Type*) [RCLike K] (x : Fin h → ℝ) (i : Fin h) : Rows h T → K :=
  Sum.elim (Sum.elim (fun j => if i=j then (x i : K) else 0) (fun _ => 0)) (fun _ => 0)
def rhs (K T : Type*) [RCLike K] (y : Fin h → ℝ) (i : Fin h) : Rows h T → K :=
  Sum.elim (Sum.elim (fun _ => 0) (fun j => if i=j then (y i : K) else 0)) (fun _ => 0)

lemma build_alt (K T : Type*) [RCLike K] (s x y : Fin h → ℝ)
    (he : ∀ i, 2*x i*y i = s i) :
    alt (lhs K T x) (rhs K T y) = canonical K T s := by
  have H (i : Fin h) : (x i : K)*y i = (s i : K)/2 := by
    rw [← he]; push_cast; ring
  ext ((i|i)|i) ((j|j)|j) <;>
    simp [alt_entries,canonical,lhs,rhs,diagonal_apply,ite_mul,mul_ite]
  all_goals by_cases hij : i = j
  all_goals simp [hij, Ne.symm, H, mul_comm, eq_comm] at *

lemma build_mass (K T : Type*) [RCLike K] [Fintype T] (x y : Fin h → ℝ) :
    RCLike.re (gram (lhs K T x) (rhs K T y)).trace = ∑ i, (x i^2 + y i^2) := by
  simp [Matrix.trace,Fintype.sum_sum_type,gram_entries,lhs,rhs,ite_mul,
    RCLike.star_def, RCLike.mul_re, Finset.sum_add_distrib, sq]

theorem canonical_iff (K T : Type*) [RCLike K] [Fintype T] [NeZero h]
    (s : Fin h → ℝ) (hs : ∀ i, 0 < s i) (m : ℝ) (n : ℕ) :
    (∃ u v : Fin n → Rows h T → K, alt u v = canonical K T s ∧
      RCLike.re (gram u v).trace = m) ↔ h ≤ n ∧ ∑ i, s i ≤ m := by
  constructor
  · rintro ⟨u,v,he,rfl⟩
    exact ⟨capacity s hs u v he, cost_canonical s u v he⟩
  · rintro ⟨hn,hm⟩
    obtain ⟨x,y,hxy,hsum⟩ := (mass_list s (fun i => (hs i).le) m).mpr hm
    rw [mass_lift, ← build_alt K T s x y hxy]
    have H := necessary h (lhs K T x) (rhs K T y)
    exact ⟨_,H.1,H.2.trans (Nat.mul_le_mul_left 2 hn),(build_mass K T x y).trans hsum⟩

theorem empty_iff [Fintype I] (W : Matrix I I K) (m : ℝ) :
    (∃ u v : Fin 0 → I → K, alt u v = W ∧ RCLike.re (gram u v).trace = m) ↔
      W = 0 ∧ m = 0 := by
  simp [gram,alt, eq_comm]

theorem zero_target (K I : Type*) [RCLike K] [Fintype I] [Nonempty I] (m : ℝ)
    (n : ℕ) [NeZero n] :
    (∃ u v : Fin n → I → K, alt u v = 0 ∧ RCLike.re (gram u v).trace = m) ↔
      0 ≤ m := by
  classical
  constructor
  · rintro ⟨u,v,hw,rfl⟩
    rw [Matrix.trace,map_sum]
    apply Finset.sum_nonneg
    intro i _
    have hh := cost_rows u v i i
    rw [hw] at hh
    simp at hh
    change 0 ≤ RCLike.re (gram u v i i)
    linarith
  · intro hm
    obtain ⟨j⟩ := ‹Nonempty I›
    let x := fun k : Fin n => fun i : I => if k=0 then (if i=j then (√m : K) else 0) else 0
    refine ⟨x,0,?_,?_⟩
    · ext i k; simp [alt_entries]
    · rw [Matrix.trace, Finset.sum_eq_single j]
      · simp [gram_entries, x, ite_mul, RCLike.star_def]
        simp [← sq, Real.sq_sqrt hm]
      · intro i _ hij
        simp [gram_entries, x, hij]
      · simp

theorem schur [Fintype I] [DecidableEq T] (A : Matrix I I K) (B : Matrix I T K) :
    (fromBlocks A B Bᴴ (1 : Matrix T T K)).PosSemidef ↔ (A-B*Bᴴ).PosSemidef := by
  letI : Invertible (1 : Matrix T T K) := ⟨1, one_mul 1, one_mul 1⟩
  simpa using Matrix.PosDef.fromBlocks₂₂ A B (Matrix.PosDef.one (n := T))

theorem enough_pairs [Fintype I] (A W : Matrix I I K) (hn : Fintype.card I ≤ n) :
    (∃ u v : Fin n → I → K, gram u v = A ∧ alt u v = W) ↔ (blk A W).PosSemidef := by
  rw [gram_iff, and_iff_left_of_imp]
  intro _
  apply (rank_le_card_width _).trans
  rw [Fintype.card_sum]; omega
end PCT
