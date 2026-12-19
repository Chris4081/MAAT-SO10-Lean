import MAATSO10.WedgeAxis

/-! Hodge duality on a hyperplane, in the project's subset basis.
An eight-form missing axis i is take i of a one-hole state.
Contracting the latter uses one row, whose norm bound has constant one. -/
noncomputable section
namespace MAAT.Fock
set_option maxHeartbeats 1500000
variable (X : Four) (i : Axis)

lemma dual4_down : put i (eat X full) = tri0 X i := by
  rw [put_eat,put_full,show eat X 0 = 0 from (eatLin X).map_zero,zero_add,take3_full]

lemma dual4_norm : en (eat X full) = N X := by
  have he : holes.level 4 (eat X full) := by
    change ∑ j, take j (put j (eat X full)) = (↑(4:ℕ):ℝ) • eat X full
    simp only [dual4_down,← take3_full]
    simp only [take3,eat,map_smul,map_sum,← Finset.smul_sum]
    norm_num
    module
  have h : ∑ j, en (put j (eat X full)) = (↑(4:ℕ):ℝ)*en (eat X full) :=
    holes.energy he
  have ha := amp0_mass X
  simp only [dual4_down,tri_norm] at h
  simp only [amp_norm,amp_slice] at ha
  norm_num at h
  linarith only [h,ha]

lemma dual4_rest : en (take i (eat X full)) = N X - T X i i := by
  have h := pyth i (eat X full)
  rw [dual4_down,tri_norm,dual4_norm] at h
  linarith only [h]

lemma one_hole {y : Space} (h : holes.level 1 y) :
    ∃ w : Coeff, rowTake w 0 full = y ∧ (∑ j, (w 0 j)^2) = en y := by
  let w : Coeff := fun _ j => put j y Finset.univ
  have hj (j : Axis) : put j y = w 0 j • full := level_top (holes.lower h j)
  refine ⟨w,?_,?_⟩
  · have hh : ∑ j, take j (put j y) = (↑(1:ℕ):ℝ) • y := h
    simpa only [hj,map_smul,Nat.cast_one,one_smul,rowTake] using hh
  · have hh : ∑ j, en (put j y) = (↑(1:ℕ):ℝ) * en y := holes.energy h
    simpa only [hj,en,br_full,Nat.cast_one,one_mul,pow_two] using hh

lemma slice_dual_bound {y : Space} (h : holes.level 1 y) :
    en (take i (eat X y)) ≤ en y * (N X - T X i i) := by
  obtain ⟨w,hw,hn⟩ := one_hole h
  have hm : take i (eat X y) = -rowTake w 0 (take i (eat X full)) := by
    rw [← hw]
    change take i (eatLin X (rowTake w 0 full)) = _
    simp only [rowTake,map_sum,map_smul]
    simp only [eatLin,LinearMap.coe_mk,AddHom.coe_mk,eat_take,take_take i _ (eat X full),
      smul_neg,Finset.sum_neg_distrib]
  rw [hm,show ∀ z, en (-z) = en z by intro z; simp [en,br]]
  have ha := row_pyth w 0 (take i (eat X full))
  rw [dual4_rest,hn] at ha
  exact (le_add_of_nonneg_right (en_pos _)).trans ha.le

lemma slice_complement : en (put i (oct0 X)) = wedgeSq X - en (portion X i) := by
  have h := pyth i (oct0 X)
  rw [oct0_down,oct_norm,← portion_norm] at h
  linarith only [h]

/-- Sharp hyperplane bound, no normalization or nonzero assumption. -/
theorem hodge_one : wedgeSq X - en (portion X i) ≤ (N X - T X i i)^2 := by
  let y := put i (oct0 X)
  have hy : holes.level 1 y := holes.lower (duality (oct0_level X) (m := 2) rfl) i
  have hu : take i (take i (eat X y)) = 0 := by
    funext s; by_cases h : i ∈ s <;> simp [take_at,h]
  have he : en y = br (take i (eat X y)) (take i (put i (amp0 X))) := by
    calc
      en y = br (oct0 X) (take i y) := by
        simpa only [br_flip (oct0 X),en] using coadj i (oct0 X) y
      _ = br (take i (eat X y)) (amp0 X) := by rw [oct_br,eat_take]
      _ = _ := by
        rw [car',if_pos rfl,br_flip _ (_-_),br_sub,coadj,hu,br_zero,sub_zero,br_flip]
  have ha := pyth i (put i (amp0 X))
  have hz : put i (put i (amp0 X)) = 0 := by
    funext s; by_cases h : i ∈ s <;> simp [put_at,h]
  rw [hz,show en 0 = 0 from br_zero _,zero_add,amp_rest] at ha
  have hcs := br_cs (take i (eat X y)) (take i (put i (amp0 X)))
  rw [← he,ha] at hcs
  rw [← slice_complement]
  change en y ≤ _
  rcases (en_pos y).eq_or_lt with h|h
  · rw [← h]; exact sq_nonneg _
  have hn : 0 ≤ N X - T X i i := by rw [← amp_rest]; exact en_pos _
  apply le_of_mul_le_mul_left _ h
  linarith only [hcs,mul_le_mul_of_nonneg_right (slice_dual_bound X i hy) hn]

end MAAT.Fock
