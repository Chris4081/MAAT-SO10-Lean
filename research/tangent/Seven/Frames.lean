import Ten.Final

noncomputable section
namespace Seven
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 8500000

/-- Indexing does not depend on support. Zero amplitudes are retained. -/
def triples := (Finset.univ : Finset Orb).powersetCard 3
def row (A : Finset Orb) := Finset.univ.filter fun j : Fin 210 => A ⊆ (numbering j).val

theorem count : triples.card = 120 := by
  rw [triples,Finset.card_powersetCard,Finset.card_univ]
  rfl

theorem in_triples (A : Finset Orb) : A ∈ triples ↔ A.card = 3 := by
  simp [triples,Finset.mem_powersetCard]

theorem width (A : Finset Orb) (a : A ∈ triples) : (row A).card = 7 := by
  have ha := (in_triples A).mp a
  have d : Aᶜ.card = 7 := by rw [Finset.card_compl,ha];rfl
  rw [←d]
  symm
  have four (i : Orb) (hi : i ∈ Aᶜ) : (insert i A).card = 4 := by
    rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp hi),ha]
  refine Finset.card_bij (fun i hi => numbering.symm ⟨insert i A,four i hi⟩) ?_ ?_ ?_
  · intro i hi
    simp [row]
  · intro i hi j hj h
    have e : insert i A = insert j A := congrArg Subtype.val (numbering.symm.injective h)
    exact (Finset.mem_insert.mp (e ▸ Finset.mem_insert_self i A)).resolve_right
      (Finset.mem_compl.mp hi)
  · intro j hj
    have ab := (Finset.mem_filter.mp hj).2
    have c := (numbering j).property
    have card : ((numbering j).val \ A).card = 1 := by rw [Finset.card_sdiff_of_subset ab,c,ha]
    obtain ⟨i,hi⟩ := Finset.card_eq_one.mp card
    have mem : i ∈ (numbering j).val \ A := hi.symm ▸ Finset.mem_singleton_self _
    refine ⟨i, Finset.mem_compl.mpr (Finset.mem_sdiff.mp mem).2, ?_⟩
    apply numbering.injective
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    change insert i A = (numbering j).val
    rw [←Finset.singleton_union,←hi,Finset.sdiff_union_of_subset ab]

theorem cover (j : Fin 210) :
    triples.filter (fun A => j ∈ row A) = (numbering j).val.powersetCard 3 := by
  ext A
  simp only [Finset.mem_filter,in_triples,row,Finset.mem_univ,true_and,Finset.mem_powersetCard]
  exact and_comm

theorem degree_four (j : Fin 210) : (triples.filter (fun A => j ∈ row A)).card = 4 := by
  rw [cover,Finset.card_powersetCard,(numbering j).property]
  rfl

theorem in_row (j : Fin 210) : ∃ A ∈ triples, j ∈ row A := by
  obtain ⟨A,h⟩ := Finset.card_pos.mp (show 0 < (triples.filter (fun A => j ∈ row A)).card by
    rw [degree_four];decide)
  exact ⟨A,Finset.mem_filter.mp h⟩

theorem double_count (f : Fin 210 → ℝ) :
    ∑ A ∈ triples, ∑ j ∈ row A, f j = 4 * ∑ j, f j := by
  have e (A : Finset Orb) : ∑ j ∈ row A, f j = ∑ j, if j ∈ row A then f j else 0 := by
    rw [←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
  simp_rw [e]
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [←Finset.sum_filter,Finset.sum_const,degree_four,nsmul_eq_mul,Nat.cast_ofNat]

theorem on_grades (f : Finset Orb → ℝ) (h : ∀ A : Finset Orb, A.card ≠ 4 → f A = 0) :
    ∑ j, f (numbering j).val = ∑ A, f A := by
  letI : Fintype Blade := Fintype.ofEquiv _ numbering
  have e := Finset.sum_subtype (F:=inferInstanceAs (Fintype Blade)) (p:=fun s : Finset Orb => s.card = 4)
    ((Finset.univ : Finset Orb).powersetCard 4)
    (by intro A; simp [Finset.mem_powersetCard]) f
  rw [numbering.sum_comp (fun j => f j.val),←e]
  exact Finset.sum_subset (Finset.subset_univ _) fun A _ a => h A (fun ha =>
    a (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A,ha⟩))

end Seven
#check Seven.count
#print axioms Seven.count
#check Seven.in_triples
#print axioms Seven.in_triples
#check Seven.width
#print axioms Seven.width
#check Seven.cover
#print axioms Seven.cover
#check Seven.degree_four
#print axioms Seven.degree_four
#check Seven.in_row
#print axioms Seven.in_row
#check Seven.double_count
#print axioms Seven.double_count
#check Seven.on_grades
#print axioms Seven.on_grades
