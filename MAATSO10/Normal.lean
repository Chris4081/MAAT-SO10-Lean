import MAATSO10.Exterior

/-! Page 5. The estimate in normal coordinates, with arbitrary slot signs.
The change of basis and Hodge transfer to these coordinates are separate. -/
noncomputable section
namespace MAAT

abbrev Nine := Fin 9
abbrev Sub9 := Finset Nine
def sets9 (n : ℕ) := (Finset.univ : Sub9).powersetCard n
def mass9 (n : ℕ) (A : Sub9 → ℝ) := ∑ s ∈ sets9 n, (A s)^2
lemma mass_pos (n : ℕ) (A : Sub9 → ℝ) : 0 ≤ mass9 n A :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

structure NormalPairing where
  pairs : Fin 4 → Sub9
  two : ∀ j, (pairs j).card = 2
  apart : ∀ i j, i ≠ j → Disjoint (pairs i) (pairs j)
  c : Fin 4 → ℝ
  unit : ∑ j, (c j)^2 = 1
  sign : Sub9 → Fin 4 → ℝ
  signs : ∀ s j, (sign s j)^2 = 1

namespace NormalPairing
variable (p : NormalPairing)

def active (s : Sub9) := Finset.univ.filter fun i => p.pairs i ⊆ s
def term (A : Sub9 → ℝ) (s : Sub9) (j : Fin 4) :=
  p.c j * p.sign s j * A (s \ p.pairs j)
def product (A : Sub9 → ℝ) (s : Sub9) := ∑ j ∈ p.active s, p.term A s j

theorem at_most_two (s : Sub9) (hs : s ∈ sets9 5) : (p.active s).card ≤ 2 := by
  have hd : (↑(p.active s) : Set (Fin 4)).PairwiseDisjoint p.pairs :=
    fun i _ j _ h => p.apart i j h
  have hh : (p.active s).biUnion p.pairs ⊆ s := by
    intro x hx
    obtain ⟨i,hi,hi'⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_filter.mp hi).2 hi'
  have le := Finset.card_le_card hh
  rw [Finset.card_biUnion hd,(Finset.mem_powersetCard.mp hs).2] at le
  simp only [p.two,Finset.sum_const,smul_eq_mul] at le
  omega

theorem column (A : Sub9 → ℝ) (j : Fin 4) :
    (∑ s ∈ sets9 5, if j ∈ p.active s then (p.term A s j)^2 else 0) ≤
      (p.c j)^2 * mass9 3 A := by
  let U := (sets9 5).filter (fun s => j ∈ p.active s)
  let erase (s : Sub9) := s \ p.pairs j
  have sub (s : Sub9) (hs : s ∈ U) : p.pairs j ⊆ s :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hs).2).2
  have inj : Set.InjOn erase ↑U := by
    intro s hs t ht he
    rw [← Finset.sdiff_union_of_subset (sub s hs),
      ← Finset.sdiff_union_of_subset (sub t ht),show s \ p.pairs j = t \ p.pairs j from he]
  have small : U.image erase ⊆ sets9 3 := by
    intro u hu
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hu
    apply Finset.mem_powersetCard.mpr
    refine ⟨Finset.subset_univ _,?_⟩
    rw [show erase s = _ from rfl,Finset.card_sdiff_of_subset (sub s hs),p.two,
      (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hs).1).2]
  have hh : (∑ s ∈ U.image erase, (A s)^2) ≤ mass9 3 A :=
    Finset.sum_le_sum_of_subset_of_nonneg small (fun _ _ _ => sq_nonneg _)
  rw [Finset.sum_image inj] at hh
  rw [← Finset.sum_filter]
  simp only [term,mul_pow,p.signs,mul_one,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hh (sq_nonneg _)

theorem product_bound (A : Sub9 → ℝ) : mass9 5 (p.product A) ≤ 2*mass9 3 A := by
  have one (s : Sub9) (hs : s ∈ sets9 5) :
      (p.product A s)^2 ≤ 2 * ∑ j, if j ∈ p.active s then (p.term A s j)^2 else 0 := by
    have cs := Finset.sum_mul_sq_le_sq_mul_sq (p.active s) (fun _ => (1:ℝ)) (p.term A s)
    simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at cs
    have le : ((p.active s).card : ℝ) ≤ 2 := by exact_mod_cast p.at_most_two s hs
    rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
    exact cs.trans (mul_le_mul_of_nonneg_right le (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have h := Finset.sum_le_sum one
  rw [← Finset.mul_sum,Finset.sum_comm (f := fun s j =>
    if j ∈ p.active s then (p.term A s j)^2 else 0)] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have g := Finset.sum_le_sum (s := Finset.univ) fun j _ => p.column A j
  rw [← Finset.sum_mul,p.unit,one_mul] at g
  exact g

theorem pairing_bound (A B : Sub9 → ℝ) :
    (∑ s ∈ sets9 5, p.product A s * B s)^2 ≤ 2*mass9 3 A*mass9 5 B :=
  (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
    (mul_le_mul_of_nonneg_right (p.product_bound A) (mass_pos 5 B))

end NormalPairing
end MAAT
