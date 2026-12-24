import Mathlib.Tactic
/-! Shuffle representatives for two copies of a four-slot tensor. -/
noncomputable section
namespace Purity16
open Equiv Finset Function
set_option maxHeartbeats 4200000
abbrev I := Fin 4
abbrev Slots := I ⊕ I
def choices : Finset (Finset Slots) := univ.powersetCard 4
def selected (σ : Perm Slots) : Finset Slots :=
  univ.image (fun i : I => σ (Sum.inl i))

theorem selected_left (σ : Perm Slots) (i : I) :
    σ (Sum.inl i) ∈ selected σ := mem_image_of_mem _ (mem_univ i)
theorem selected_right (σ : Perm Slots) (i : I) :
    σ (Sum.inr i) ∉ selected σ := by
  intro hi
  obtain ⟨j,_,hj⟩ := mem_image.mp hi
  cases σ.injective hj

theorem selected_iff (σ : Perm Slots) (i : Slots) :
    σ i ∈ selected σ ↔ i.isLeft := by
  cases i with
  | inl i => exact iff_of_true (selected_left σ i) rfl
  | inr i => exact iff_of_false (selected_right σ i) (by simp)

theorem same_set (σ τ : Perm Slots) (h : selected σ = selected τ) :
    ∃ a b : Perm I, τ = σ * a.sumCongr b := by
  let c := σ⁻¹ * τ
  have hc (i : Slots) : (c i).isLeft ↔ i.isLeft := by
    rw [← selected_iff σ, h, ← selected_iff τ i]
    simp [c]
  have hl (i : I) : ∃ j : I, c (Sum.inl i) = Sum.inl j := by
    have hu := (hc (Sum.inl i)).mpr rfl
    cases hv : c (Sum.inl i) with
    | inl j => exact ⟨j,rfl⟩
    | inr j => rw [hv] at hu; contradiction
  have hr (i : I) : ∃ j : I, c (Sum.inr i) = Sum.inr j := by
    have hu := hc (Sum.inr i)
    cases hv : c (Sum.inr i) with
    | inr j => exact ⟨j,rfl⟩
    | inl j => rw [hv] at hu; simp at hu
  choose a ha using hl
  choose b hb using hr
  have ai : Injective a := fun i j h' =>
    Sum.inl.inj (c.injective (by rw [ha,ha,h']))
  have bi : Injective b := fun i j h' =>
    Sum.inr.inj (c.injective (by rw [hb,hb,h']))
  let A := Equiv.ofBijective a ⟨ai,Finite.injective_iff_surjective.mp ai⟩
  let B := Equiv.ofBijective b ⟨bi,Finite.injective_iff_surjective.mp bi⟩
  have eq : c = Perm.sumCongr A B := by
    ext x
    cases x with
    | inl i => exact ha i
    | inr i => exact hb i
  exact ⟨A,B,by rw [← eq]; simp [c]⟩

theorem move_set {s t : Finset I} (h : s.card=t.card) :
    ∃ a : Perm I, ∀ i : I, a i ∈ t ↔ i ∈ s := by
  let P := fun i => i ∈ s
  let Q := fun i => i ∈ t
  let x : Subtype P ≃ Subtype Q := equivOfCardEq h
  have hc : Fintype.card {i // ¬P i} = Fintype.card {i // ¬Q i} := by
    simp [P,Q,Fintype.card_subtype_compl,h]
  let y := Fintype.equivOfCardEq hc
  let a := (sumCompl P).symm.trans ((Equiv.sumCongr x y).trans (sumCompl Q))
  refine ⟨a,?_⟩
  intro i
  obtain ⟨j,rfl⟩ := (sumCompl P).surjective i
  cases j with
  | inl j =>
    have he : a ((sumCompl P) (Sum.inl j)) = ↑(x j) := by simp only [a,trans_apply,symm_apply_apply]; rfl
    rw [he,sumCompl_apply_inl]; exact iff_of_true (x j).property j.property
  | inr j =>
    have he : a ((sumCompl P) (Sum.inr j)) = ↑(y j) := by simp only [a,trans_apply,symm_apply_apply]; rfl
    rw [he,sumCompl_apply_inr]; exact iff_of_false (y j).property j.property

-- The canonical swap of the first n positions.
def trans (i : I) : Perm Slots := Equiv.swap (.inl i) (.inr i)
def swaps (n : ℕ) : Perm Slots :=
  (if 0 < n then trans 0 else 1) * (if 1 < n then trans 1 else 1) *
  (if 2 < n then trans 2 else 1) * (if 3 < n then trans 3 else 1)
theorem swaps_apply (n : ℕ) (hn : n ≤ 4) (i : I) :
    swaps n (.inl i) = (if i.val < n then Sum.inr i else Sum.inl i) ∧
    swaps n (.inr i) = (if i.val < n then Sum.inl i else Sum.inr i) := by
  interval_cases n <;> fin_cases i <;> decide
theorem swaps_sign (n : ℕ) (hn : n ≤ 4) :
    Perm.sign (swaps n) = (-1)^n := by
  have e (i : I) : Perm.sign (trans i) = -1 := Perm.sign_swap (by simp)
  interval_cases n <;> norm_num [swaps, e]

theorem front_card (n : ℕ) (hn : n ≤ 4) :
    (univ.filter (fun i : I => i.val < n)).card = n := by
  interval_cases n <;> decide

theorem representative (s : Finset Slots) (hs : s ∈ choices) :
    ∃ a b : Perm I, selected (a.sumCongr b * swaps s.toRight.card) = s := by
  let n := s.toRight.card
  have h := (mem_powersetCard.mp hs).2
  have hc : s.toLeft.card+s.toRight.card=s.card := card_toLeft_add_card_toRight
  have hn : n ≤ 4 := by unfold n;omega
  let t := univ.filter (fun i : I => i.val < n)
  have ht : t.card=n := front_card n hn
  obtain ⟨a,ha⟩ := move_set (s:=tᶜ) (t:=s.toLeft) (by
    rw [card_compl,ht,Fintype.card_fin]; unfold n; omega)
  obtain ⟨b,hb⟩ := move_set (t:=s.toRight) ht
  refine ⟨a,b,?_⟩
  ext x
  obtain ⟨j,rfl⟩ := (a.sumCongr b).surjective x
  have e : swaps n * swaps n = 1 := by
    ext k
    cases k with
    | inl i | inr i =>
      by_cases hi : i.val < n <;> simp [Perm.mul_apply,(swaps_apply n hn i).1,(swaps_apply n hn i).2,hi]
  have target : a.sumCongr b j ∈ selected (a.sumCongr b * swaps n) ↔ (swaps n j).isLeft := by
    simpa [← Perm.mul_apply,mul_assoc,e] using selected_iff (a.sumCongr b * swaps n) (swaps n j)
  rw [target]
  cases j with
  | inl i =>
    rw [Perm.sumCongr_apply,Sum.map_inl,← mem_toLeft,ha,(swaps_apply n hn i).1]
    by_cases hi : i.val < n <;> simp [hi,t]; omega
  | inr i =>
    rw [Perm.sumCongr_apply,Sum.map_inr,← mem_toRight,hb,(swaps_apply n hn i).2]
    by_cases hi : i.val < n <;> simp [hi,t]

def rep (s : Finset Slots) : Perm Slots :=
  if hs : s ∈ choices then
    (representative s hs).choose.sumCongr (representative s hs).choose_spec.choose *
      swaps s.toRight.card
  else 1

theorem rep_selected {s : Finset Slots} (hs : s ∈ choices) : selected (rep s) = s := by
  rw [rep,dif_pos hs]
  exact (representative s hs).choose_spec.choose_spec

theorem count (n : ℕ) (hn : n ≤ 4) :
    (choices.filter (fun s => s.toRight.card=n)).card = (Nat.choose 4 n)^2 := by
  interval_cases n <;> decide

end Purity16
