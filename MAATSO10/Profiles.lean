import MAATSO10.Mix
noncomputable section
namespace MAAT

variable {n : ℕ}

def Paired (s : Fin n → Blade) := ∀ i, (profile s i).card = 0 ∨ (profile s i).card = 2

lemma paired_entry {M : TensorD n} (ho : OrthTensor M) (hn : n ≤ 4)
    (h : ∃ s, M (bladeVec ∘ s) ≠ 0) : ∃ s, Paired s ∧ M (bladeVec ∘ s) ≠ 0 := by
  classical
  let A := Finset.univ.filter fun s : Fin n → Blade => M (bladeVec ∘ s) ≠ 0
  have ha : A.Nonempty := by simpa [Finset.Nonempty,A] using h
  obtain ⟨s,hs,hm⟩ := Finset.exists_max_image A (fun s => (used s).card) ha
  have hne := (Finset.mem_filter.mp hs).2
  refine ⟨s,?_,hne⟩
  intro i
  have hb : (profile s i).card ≤ n := by simpa using (profile s i).card_le_univ
  obtain ⟨r,hr⟩ := parity ho s hne i
  by_contra! hbad
  have h4 : n = 4 := by omega
  subst n
  apply maximal_no_common M ho s hne (fun t ht => hm t (by simp [A,ht])) i
  have he : profile s i = Finset.univ := Finset.eq_of_subset_of_card_le
    (Finset.subset_univ _) (by simp; omega)
  intro k; rw [← mem_profile,he]; simp

def edge (s : Fin n → Blade) (i j : Fin n) :=
  (Finset.univ.filter fun a => a ∈ (s i).val ∧ a ∈ (s j).val).card

lemma edge_sym (s : Fin n → Blade) (i j : Fin n) : edge s i j = edge s j i := by
  simp [edge,and_comm]

@[simp] lemma edge_self (s : Fin n → Blade) (i : Fin n) : edge s i i = 4 := by
  simp [edge,(s i).property]

lemma edge_sum {s : Fin n → Blade} (hs : Paired s) (i : Fin n) : ∑ j, edge s i j = 8 := by
  simp only [edge,Finset.card_filter]
  rw [Finset.sum_comm]
  have he (a : Axis) : (∑ j, if a ∈ (s i).val ∧ a ∈ (s j).val then 1 else 0 : ℕ) =
      if a ∈ (s i).val then 2 else 0 := by
    by_cases h : a ∈ (s i).val
    · have hp := Finset.card_pos.mpr ⟨i,(mem_profile s a i).mpr h⟩
      have hh := (hs a).resolve_left hp.ne'
      simpa only [h,true_and,if_true,profile,Finset.card_filter] using hh
    · simp [h]
  simp_rw [he]
  rw [← Finset.sum_filter]
  norm_num [(s i).property]

lemma paired_perm (s : Fin n → Blade) (hs : Paired s) (σ : Equiv.Perm (Fin n)) :
    Paired (s ∘ σ) := by
  intro a
  have he : (profile (s ∘ σ) a).card = (profile s a).card := by
    simp only [profile,Finset.card_filter,Function.comp_apply]
    exact Equiv.sum_comp σ (fun i => if a ∈ (s i).val then (1:ℕ) else 0)
  rw [he]; exact hs a

def tally (s : Fin n → Blade) (p : Finset (Fin n)) :=
  (Finset.univ.filter fun a => profile s a = p).card

lemma tally_sum (s : Fin n → Blade) : ∑ p, tally s p = Fintype.card Axis := by
  simpa [tally] using Finset.sum_fiberwise Finset.univ (profile s) (fun _ => (1:ℕ))

lemma tally_pair {s : Fin n → Blade} (hs : Paired s) {i j : Fin n} (h : i ≠ j) :
    tally s {i,j} = edge s i j := by
  unfold tally edge
  congr 1
  ext a
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,← mem_profile]
  constructor
  · intro he; simp [he]
  · rintro ⟨hi,hj⟩
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro z hz; simp at hz; rcases hz with rfl|rfl <;> assumption
    · have hh := hs a
      rw [Finset.card_pair h]
      omega

lemma tally_zero {s : Fin n → Blade} (hs : Paired s) {p : Finset (Fin n)}
    (h : p ≠ ∅) (h₂ : p.card ≠ 2) : tally s p = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  have hh := hs i
  rw [(Finset.mem_filter.mp hi).2] at hh
  exact h (Finset.card_eq_zero.mp (hh.resolve_right h₂))

lemma edge_tally {s t : Fin n → Blade} (hs : Paired s) (ht : Paired t)
    (ha : ∀ i j, edge s i j = edge t i j) (p : Finset (Fin n)) :
    tally s p = tally t p := by
  have aux (q : Finset (Fin n)) (h : q ≠ ∅) : tally s q = tally t q := by
    by_cases h₂ : q.card = 2
    · obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp h₂
      rw [tally_pair hs hij,tally_pair ht hij,ha]
    · rw [tally_zero hs h h₂,tally_zero ht h h₂]
  by_cases hp : p = ∅
  · subst p
    have hh := (tally_sum s).trans (tally_sum t).symm
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ∅),
      ← Finset.add_sum_erase _ (tally t) (Finset.mem_univ ∅)] at hh
    have he : ∑ q ∈ Finset.univ.erase ∅, tally s q = ∑ q ∈ Finset.univ.erase ∅, tally t q :=
      Finset.sum_congr rfl fun q hq => aux q (Finset.mem_erase.mp hq).1
    rw [he] at hh
    exact Nat.add_right_cancel hh
  · exact aux p hp

lemma paired_transport {M : TensorD n} (ho : OrthTensor M) {s t : Fin n → Blade}
    (hs : Paired s) (ht : Paired t) (ha : ∀ i j, edge s i j = edge t i j)
    (hz : M (bladeVec ∘ t) = 0) : M (bladeVec ∘ s) = 0 := by
  let L (p : Finset (Fin n)) : {a // profile s a = p} ≃ {a // profile t a = p} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype,Fintype.card_subtype]; exact edge_tally hs ht ha p)
  let σ := ((Equiv.sigmaFiberEquiv (profile s)).symm.trans
    (Equiv.sigmaCongrRight L)).trans (Equiv.sigmaFiberEquiv (profile t))
  exact move_zero ho hz σ fun a => (L (profile s a) ⟨a,rfl⟩).property.symm
end MAAT
