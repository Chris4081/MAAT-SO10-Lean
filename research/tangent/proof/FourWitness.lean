import AllNeighbors
noncomputable section
namespace Audit
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single Rest BasisF Finset LinearF
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6500000
set_option maxRecDepth 3500


def adjacent (A : Tile) := univ.filter (fun i : Fin 10 => (A ∩ PairLift.blade i).card = 1)

set_option maxHeartbeats 15000000
theorem four_cells : ∀ A : Finset Orb, A.card = 4 → (adjacent A).card ≤ 4 := by
  decide +kernel

theorem inverse_hit (f : Equiv.Perm Orb) (A B : Tile) :
    (f.symm.finsetCongr A ∩ B).card = (A ∩ f.finsetCongr B).card := by
  have e : f.finsetCongr (f.symm.finsetCongr A ∩ B) = A ∩ f.finsetCongr B := by
    ext j
    simp only [Equiv.finsetCongr_apply,mem_map_equiv,mem_inter,Equiv.symm_apply_apply]
  rw [← e]
  simp

theorem four_pay (x y : Input) (f : Equiv.Perm Orb) (p : ToPair.paired y f)
    (A : Tile) (ha : A.card = 4) :
    (∑ B, pay x y A B) ≤ 4 * maxOne x := by
  let I := adjacent (f.symm.finsetCongr A)
  let T := I.image (fun i => f.finsetCongr (PairLift.blade i))
  have small : T.card ≤ 4 := card_image_le.trans (four_cells _ (by simpa using ha))
  have nn : 0 ≤ maxOne x :=
    (one_nonneg x (∅,∅)).trans (le_sup' (Single.term x) (mem_univ _))
  have eq : ∑ B ∈ T, pay x y A B = ∑ B, pay x y A B := by
    apply sum_subset (subset_univ _)
    intro B _ nb
    unfold pay
    split
    · rename_i h
      unfold Single.term
      split
      · rename_i e
        exfalso
        apply nb
        obtain ⟨s,rfl⟩ := f.finsetCongr.surjective B
        have ca : s.card = 4 := by
          by_contra v
          exact h.2 (load_grade y _ (by simpa using v))
        obtain ⟨i,rfl⟩ := ToPair.finite_blades s ca (fun i => by
          simpa only [Equiv.finsetCongr_apply,mem_map_equiv,Equiv.symm_apply_apply] using p _ h.2 i)
        exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,(inverse_hit f A _).trans e⟩,rfl⟩
      rfl
    rfl
  rw [←eq]
  have z := sum_le_card_nsmul T (pay x y A) (maxOne x) (by
    intro B _
    unfold pay
    split
    · exact le_sup' (Single.term x) (mem_univ _)
    exact nn)
  rw [nsmul_eq_mul] at z
  exact z.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast small) nn)

end Audit
#check Audit.four_cells
#print axioms Audit.four_cells
#check Audit.inverse_hit
#print axioms Audit.inverse_hit
#check Audit.four_pay
#print axioms Audit.four_pay
