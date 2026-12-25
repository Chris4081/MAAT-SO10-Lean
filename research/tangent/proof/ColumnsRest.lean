import SupportRest

noncomputable section
namespace Rest
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 8500000

theorem primary (x : Input) (j : Fin 210) : bladeForm x j ∈ plane x j := by
  refine ⟨(0,-1),?_⟩
  change combined x j 0 (-1) = _
  have z : Seven.cut j 0 = 0 := by ext s : 1; simp [Seven.cut]
  simp [combined,testColumn,pooled,z]

theorem nearby (x : Input) (j l : Fin 210) (hl : 3 ≤ hits j l) :
    cut j (bladeForm x l) ∈ plane x j := by
  by_cases eq : l = j
  · rw [eq,cut_self]
    exact primary x j
  let A := (numbering j).val ∩ (numbering l).val
  have hj : A ⊆ (numbering j).val := Finset.inter_subset_left
  have hu : A ⊆ (numbering l).val := Finset.inter_subset_right
  have ca : A.card = 3 := by
    change 3 ≤ A.card at hl
    by_contra ne
    have ge : 4 ≤ A.card := by omega
    have f := Finset.eq_of_subset_of_card_le hj ((numbering j).property.le.trans ge)
    have g := Finset.eq_of_subset_of_card_le hu ((numbering l).property.le.trans ge)
    exact eq (numbering.injective (Subtype.ext (g.symm.trans f)))
  have ha : A ∈ through j := Finset.mem_filter.mpr
    ⟨(in_triples A).mpr ca,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  have hm : l ∈ (row A).erase j := Finset.mem_erase.mpr
    ⟨eq,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩⟩
  let c : Mix := fun B i => if B = A ∧ i = l then 1 else 0
  refine ⟨(c,0),?_⟩
  change combined x j c 0 = _
  rw [combined,zero_smul,sub_zero,Finset.sum_eq_single_of_mem A ha]
  · rw [testColumn,pooled,Finset.sum_eq_single_of_mem l hm]
    · simp [c]
    intro i _ ne
    simp [c,ne]
  intro B _ ne
  have z : Seven.cut j 0 = 0 := by ext s : 1; simp [Seven.cut]
  simp [testColumn,pooled,c,ne,z]

end Rest
#check Rest.primary
#print axioms Rest.primary
#check Rest.nearby
#print axioms Rest.nearby
