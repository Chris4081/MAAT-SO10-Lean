import FermionGeometry.Slices16
noncomputable section
namespace DeletionFock16
open Fock16
set_option maxHeartbeats 4200000
set_option maxRecDepth 5000

def block (X : Slices16.Field) (k : ℕ) : Slices16.Field := WithLp.toLp 2 fun s =>
    if miss first s=k then X s else 0
def term (X : Slices16.Field) (k l : ℕ) (i j : Fin 10) : ℂ :=
    pair (put i (block X k)) (put j (block X l))
def both (X : Slices16.Field) (k l : ℕ) (i j : Fin 10) : ℂ := term X k l i j + term X l k i j
theorem block_mass (X : Slices16.Field) (k : ℕ) : ‖block X k‖^2 = mass first X k := by
  rw [EuclideanSpace.norm_sq_eq,mass]
  apply Finset.sum_congr rfl
  intro s _
  by_cases h : miss first s=k <;> simp [h,block]

private def count (i : Fin 10) := ∑ a, if first a=i then 1 else 0
private lemma count_first (i : Fin 4) : count (first i) = 1 := by simp [count]
private lemma count_last (i : Fin 6) : count (last i) = 0 := by
  have t : ∀ a b, first a ≠ last b := by decide
  simp [count,t]

private lemma misses (s : Finset (Fin 10)) :
    miss first s = ∑ i, if first i ∉ s then 1 else 0 := by
  rw [← Finset.sum_filter]
  simp [miss]

private lemma erase_misses {i : Fin 10} {s : Finset (Fin 10)} (h : i ∈ s) :
    miss first (s.erase i) = miss first s + count i := by
  rw [misses,misses,count,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  by_cases t : first k=i <;> simp [t,h,Finset.mem_erase]

private lemma split_misses (s : Finset (Fin 10)) :
    miss first s + miss first sᶜ = 4 := by
  rw [misses,misses,← Finset.sum_add_distrib]
  have h (i : Fin 4) :
      (if first i ∉ s then 1 else 0) + (if first i ∉ sᶜ then 1 else 0) = 1 := by
    by_cases t : first i ∈ s <;> simp [t]
  simp only [h,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one]

private def atom (X : Slices16.Field) (i j : Fin 10) (s : Finset (Fin 10)) : ℂ :=
  phase s * put i X s * put j X sᶜ

private lemma atom_cases (X : Slices16.Field) (i j : Fin 10) (s : Finset (Fin 10)) :
    atom X i j s = 0 ∨
    miss first (s.erase i) + miss first (sᶜ.erase j) = 4 + count i + count j := by
  by_cases t : i ∈ s
  · by_cases u : j ∈ sᶜ
    · right
      rw [erase_misses t,erase_misses u]
      have h := split_misses s
      omega
    · left; simp only [atom,put_at,if_neg u,mul_zero]
  · left; simp only [atom,put_at,if_neg t,mul_zero,zero_mul]

private lemma term_sum (X : Slices16.Field) (k l : ℕ) (i j : Fin 10) :
    term X k l i j =
      ∑ s : Finset (Fin 10), if miss first (s.erase i)=k ∧ miss first (sᶜ.erase j)=l
        then atom X i j s else 0 := by
  rw [term,pair_formula]
  apply Finset.sum_congr rfl
  intro s _
  by_cases h : miss first (s.erase i)=k <;> by_cases q : miss first (sᶜ.erase j)=l <;>
    by_cases b : i ∈ s <;> by_cases d : j ∈ sᶜ <;> simp [h,q,b,d,atom,put_at,block]

private lemma scaled_sum (X : Slices16.Field) (i j : Fin 10) :
    coeff (scaled first X) i j =
      ∑ s : Finset (Fin 10), ((wt (miss first (s.erase i)):ℂ) * wt (miss first (sᶜ.erase j))) *
        atom X i j s := by
  rw [coeff,pair_formula]
  apply Finset.sum_congr rfl
  intro s _
  by_cases h : i ∈ s <;> by_cases q : j ∈ sᶜ <;>
    simp [h,q,atom,put_at,scaled]
  ring

private lemma coeff_sum (X : Slices16.Field) (i j : Fin 10) :
    coeff X i j = ∑ s, atom X i j s := by
  rw [coeff,pair_formula]
  exact Finset.sum_congr rfl fun _ _ => rfl

theorem out_m (X : Slices16.Field) (a b : Fin 6) :
  coeff X (last a) (last b) = both X 0 4 (last a) (last b) +
    both X 1 3 (last a) (last b) + coeff (block X 2) (last a) (last b) := by
  change _ = _ + term X 2 2 (last a) (last b)
  simp only [coeff_sum,both,term_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  rcases atom_cases X (last a) (last b) s with z|c
  · simp [z]
  rw [count_last,count_last] at c
  generalize miss first (s.erase (last a))=k at c ⊢
  generalize miss first (sᶜ.erase (last b))=l at c ⊢
  have p : k ≤ 4 := by omega
  have q : l = 4-k := by omega
  rw [q]
  interval_cases k <;> norm_num

theorem row_block (X : Slices16.Field) (k : ℕ) (s : Slices16.Face4) :
    Slices16.row (block X k) s = if 4-s.card=k then Slices16.row X s else 0 := by
  ext t : 1
  change (if miss first (Slices16.join s t)=k then X (Slices16.join s t) else 0) = _
  rw [Slices16.missed]
  split <;> rfl
theorem out_v (X : Slices16.Field) (a : Fin 4) (b : Fin 6) :
  coeff X (first a) (last b) = both X 1 4 (first a) (last b) +
    both X 2 3 (first a) (last b) := by
  simp only [coeff_sum,both,term_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  rcases atom_cases X (first a) (last b) s with z|c
  · simp [z]
  rw [count_first,count_last] at c
  have p := miss_le first (s.erase (first a))
  have p' := miss_le first (sᶜ.erase (last b))
  generalize miss first (s.erase (first a))=k at c p ⊢
  generalize miss first (sᶜ.erase (last b))=l at c p' ⊢
  have q : l = 5-k := by omega
  have low : 1 ≤ k := by omega
  rw [q]
  interval_cases k <;> norm_num

theorem scaled_v (X : Slices16.Field) (a : Fin 4) (b : Fin 6) :
  coeff (scaled first X) (first a) (last b) = 0.312 * both X 1 4 (first a) (last b) +
    0.897 * both X 2 3 (first a) (last b) := by
  simp only [scaled_sum,both,term_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  rcases atom_cases X (first a) (last b) s with z|c
  · simp [z]
  rw [count_first,count_last] at c
  have p := miss_le first (s.erase (first a))
  have p' := miss_le first (sᶜ.erase (last b))
  generalize miss first (s.erase (first a))=k at c p ⊢
  generalize miss first (sᶜ.erase (last b))=l at c p' ⊢
  have q : l = 5-k := by omega
  have low : 1 ≤ k := by omega
  rw [q]
  interval_cases k <;> norm_num [wt]

theorem out_y (X : Slices16.Field) (a b : Fin 4) :
  coeff X (first a) (first b) = both X 2 4 (first a) (first b) + term X 3 3 (first a) (first b) := by
  simp only [coeff_sum,both,term_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  rcases atom_cases X (first a) (first b) s with z|c
  · simp [z]
  rw [count_first,count_first] at c
  have p := miss_le first (s.erase (first a))
  have p' := miss_le first (sᶜ.erase (first b))
  generalize miss first (s.erase (first a))=k at c p ⊢
  generalize miss first (sᶜ.erase (first b))=l at c p' ⊢
  have q : l = 6-k := by omega
  have low : 2 ≤ k := by omega
  rw [q]
  interval_cases k <;> norm_num

theorem scaled_y (X : Slices16.Field) (a b : Fin 4) :
  coeff (scaled first X) (first a) (first b) =
    0.58305 * both X 2 4 (first a) (first b) + term X 3 3 (first a) (first b) := by
  simp only [scaled_sum,both,term_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  rcases atom_cases X (first a) (first b) s with z|c
  · simp [z]
  rw [count_first,count_first] at c
  have p := miss_le first (s.erase (first a))
  have p' := miss_le first (sᶜ.erase (first b))
  generalize miss first (s.erase (first a))=k at c p ⊢
  generalize miss first (sᶜ.erase (first b))=l at c p' ⊢
  have q : l = 6-k := by omega
  have low : 2 ≤ k := by omega
  rw [q]
  interval_cases k <;> norm_num [wt]

end DeletionFock16
