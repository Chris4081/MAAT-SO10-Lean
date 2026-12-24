import FermionGeometry.Slices16
noncomputable section
namespace Factor16
open Fock16 DeletionFock16 Slices16
set_option maxHeartbeats 3200000

theorem join_compl (s : Face4) (t : Face6) :
    (join s t)ᶜ = join sᶜ tᶜ := by
  ext a
  rcases Slices16.split a with ⟨i,rfl⟩ | ⟨j,rfl⟩ <;> simp

theorem join_full : join Finset.univ Finset.univ = Finset.univ := by
  ext a
  rcases Slices16.split a with ⟨i,rfl⟩ | ⟨j,rfl⟩ <;> simp

theorem join_erase_in (s : Face4) (t : Face6) (i : Fin 4) :
    (join s t).erase (first i) = join (s.erase i) t := by
  ext a
  rcases Slices16.split a with ⟨i,rfl⟩ | ⟨j,rfl⟩ <;> simp [Ne.symm (sep _ _)]

theorem join_erase_out (s : Face4) (t : Face6) (j : Fin 6) :
    (join s t).erase (last j) = join s (t.erase j) := by
  ext a
  rcases Slices16.split a with ⟨i,rfl⟩ | ⟨j,rfl⟩ <;> simp [sep]

theorem join_prod (s : Face4) (t : Face6) (f : Fin 10 → ℂ) :
    ∏ k ∈ join s t, f k = (∏ i ∈ s, f (first i)) * ∏ j ∈ t, f (last j) := by
  have d : Disjoint (s.map first) (t.map last) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨y,_,h⟩ := Finset.mem_map.mp hj
    exact sep x y h.symm
  rw [join, Finset.prod_union d,Finset.prod_map,Finset.prod_map]

theorem sg_in (i : Fin 4) (s : Face4) (t : Face6) :
    sg (first i) (join s t) = sg i s := by
  have a : ∀ i j, first i < first j ↔ i < j := by decide
  have b : ∀ i j, ¬last j < first i := by decide
  simp [sg,join_prod,a,b]

theorem sg_out (j : Fin 6) (s : Face4) (t : Face6) :
    sg (last j) (join s t) = (-1:ℂ)^s.card * sg j t := by
  have a : ∀ i j, last i < last j ↔ i < j := by decide
  have b : ∀ i j, first i < last j := by decide
  simp [sg,join_prod,a,b]

theorem phase_join (s : Face4) (t : Face6) :
    phase (join s t) = phase s * phase t := by
  have a (i : Fin 4) : sg (first i) Finset.univ = sg i Finset.univ := by
    rw [← join_full,sg_in]
  have b (j : Fin 6) : sg (last j) Finset.univ = sg j Finset.univ := by
    rw [← join_full,sg_out]
    norm_num
  simp only [phase,join_prod,a,b]

theorem factor (X Y : H (Fin 10)) :
    pair X Y = ∑ s : Face4, phase s * pair (row X s) (row Y sᶜ) := by
  rw [pair_formula,← Equiv.sum_comp Slices16.equiv,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [pair_formula,Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  change phase (join s t) * X (join s t) * Y ((join s t)ᶜ) =
    phase s * (phase t * X (join s t) * Y (join sᶜ tᶜ))
  rw [phase_join,join_compl]
  ring

theorem row_put_in (X : H (Fin 10)) (i : Fin 4) (s : Face4) :
    row (put (first i) X) s = if i ∈ s then sg i s • row X (s.erase i) else 0 := by
  ext t : 1
  change put (first i) X (join s t) = _
  simp only [put_at,mem₁,sg_in]
  split
  · rw [join_erase_in];rfl
  · rfl

theorem row_put_out (X : H (Fin 10)) (j : Fin 6) (s : Face4) :
    row (put (last j) X) s = ((-1:ℂ)^s.card) • put j (row X s) := by
  ext t : 1
  change put (last j) X (join s t) = (-1:ℂ)^s.card * put j (row X s) t
  simp only [put_at,mem₂,sg_out]
  split
  · rw [mul_assoc,join_erase_out]; rfl
  · rw [mul_zero]

end Factor16
