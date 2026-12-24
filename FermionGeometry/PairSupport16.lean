import FermionGeometry.Blade16
noncomputable section
namespace Purity16
open Finset Equiv Function Fock16 DeletionFock16
set_option maxHeartbeats 4200000
def leftS (x : Eight) := supp (x ∘ Sum.inl)
def rightS (x : Eight) := supp (x ∘ Sum.inr)
def middle (i j : Orb) := (univ : Finset (Finset Orb)).filter
  (fun s => i ∈ s ∧ j ∉ s ∧ s.card = 5)
def coeff (X : Space) (i j : Orb) (s : Finset Orb) :=
  phase s * (put i X s) * (put j X sᶜ)
variable {i j : Orb} {x : Eight}

theorem left_image (x : Eight) {s : Finset Slots} (hs : s ∈ choices) :
    leftS (x ∘ rep s) = s.image x := by
  have he : leftS (x ∘ rep s) = (selected (rep s)).image x := by
    unfold leftS supp selected
    rw [image_image]
    rfl
  rw [he,rep_selected hs]

theorem miss_axes (hx : supp x = {i,j}ᶜ) (k : Slots) : x k ≠ i ∧ x k ≠ j := by
  have h : x k ∈ supp x := mem_image_of_mem x (mem_univ k)
  rw [hx] at h
  simpa using h

theorem inserted_compl (ij : i < j) (xi : Injective x) (hx : supp x = {i,j}ᶜ) :
    (insert i (leftS x))ᶜ = insert j (rightS x) := by
  have li : i ∉ leftS x := by
    intro w
    obtain ⟨k,_,h⟩ := mem_image.mp w
    exact (miss_axes hx (.inl k)).1 h
  have rj : j ∉ rightS x := by
    intro w
    obtain ⟨k,_,h⟩ := mem_image.mp w
    exact (miss_axes hx (.inr k)).2 h
  symm
  apply eq_of_subset_of_card_le
  · intro y hy
    rw [mem_compl]
    intro hz
    rcases mem_insert.mp hy with rfl|yr <;> rcases mem_insert.mp hz with he|yl
    · exact ij.ne he.symm
    · obtain ⟨k,_,h⟩ := mem_image.mp yl
      exact (miss_axes hx (.inl k)).2 h
    · obtain ⟨k,_,h⟩ := mem_image.mp yr
      exact (miss_axes hx (.inr k)).1 (h.trans he)
    · obtain ⟨k,_,h⟩ := mem_image.mp yr
      obtain ⟨l,_,g⟩ := mem_image.mp yl
      have ex : (Sum.inr k : Slots) = .inl l := xi (h.trans g.symm)
      contradiction
  · have l : (leftS x).card = 4 := (supp_card _).mpr (xi.comp Sum.inl_injective)
    have r : (rightS x).card = 4 := (supp_card _).mpr (xi.comp Sum.inr_injective)
    rw [card_compl,card_insert_of_notMem li,card_insert_of_notMem rj,l,r]
    decide

theorem pair_restricted (X : Space) (gr : grade 4 X) (i j : Orb) :
    pair (put i X) (put j X) = ∑ s ∈ middle i j, coeff X i j s := by
  rw [pair_formula]
  symm
  unfold coeff
  refine sum_subset (subset_univ _) ?_
  intro s _ hs
  by_cases hi : i ∈ s
  · by_cases hj : j ∈ s
    · simp [put_at,hj]
    · have h : s.card ≠ 5 := fun e => hs (mem_filter.mpr ⟨mem_univ _,hi,hj,e⟩)
      have k : (s.erase i).card ≠ 4 := by rw [card_erase_of_mem hi];omega
      rw [put_at,if_pos hi,gr _ k];ring
  · simp [put_at,hi]

theorem reindex_middle (X : Space) (xi : Injective x) (hx : supp x = {i,j}ᶜ) :
    ∑ s ∈ choices, coeff X i j (insert i (s.image x)) =
      ∑ u ∈ middle i j, coeff X i j u := by
  have no (s : Finset Slots) : i ∉ s.image x ∧ j ∉ s.image x := by
    constructor
    · intro hi
      obtain ⟨k,_,h⟩ := mem_image.mp hi
      exact (miss_axes hx k).1 h
    · intro hj
      obtain ⟨k,_,h⟩ := mem_image.mp hj
      exact (miss_axes hx k).2 h
  have ij : i ≠ j := by
    intro h
    have hc : (supp x).card=8 := (supp_card _).mpr xi
    rw [hx,h,pair_eq_singleton,card_compl,card_singleton,Fintype.card_fin] at hc
    contradiction
  refine sum_bij (fun s _ => insert i (s.image x)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro s hs
    refine mem_filter.mpr ⟨mem_univ _,mem_insert_self _ _,?_,?_⟩
    · simp [ij.symm,(no s).2]
    · rw [card_insert_of_notMem (no s).1,card_image_of_injective _ xi,(mem_powersetCard.mp hs).2]
  · intro s _ t _ h
    have e := congrArg (fun u : Finset Orb => u.erase i) h
    dsimp at e
    rw [erase_insert (no s).1,erase_insert (no t).1] at e
    exact Finset.image_injective xi e
  · intro u hu
    obtain ⟨hi,hj,hc⟩ := (mem_filter.mp hu).2
    let s := univ.filter (fun k : Slots => x k ∈ u.erase i)
    have eq : s.image x = u.erase i := by
      ext k
      constructor
      · intro w
        obtain ⟨t,ht,rfl⟩ := mem_image.mp w
        exact (mem_filter.mp ht).2
      · intro w
        have z : k ∈ supp x := by
          have kn := (mem_erase.mp w).1
          have hn : k ≠ j := fun e => hj (e ▸ (mem_erase.mp w).2)
          simp [hx,kn,hn]
        obtain ⟨t,_,rfl⟩ := mem_image.mp z
        exact mem_image.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,w⟩,rfl⟩
    have cs : s.card = 4 := by
      rw [← card_image_of_injective s xi,eq,card_erase_of_mem hi,hc]
    exact ⟨s,mem_powersetCard.mpr ⟨subset_univ _,cs⟩,by dsimp;rw [eq,insert_erase hi]⟩

end Purity16
