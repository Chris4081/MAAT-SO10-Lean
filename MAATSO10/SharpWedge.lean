import MAATSO10.SharpPair
/-! Global improvement of the exterior-square bound in dimension ten. -/
noncomputable section
namespace MAAT
namespace Fock
set_option maxHeartbeats 850000
variable (X : Four)

lemma tri_fixed (i : Axis) : put i (tri0 X i) = 0 := by
  have he (j k : Axis) : e X i i j k = 0 := by linarith only [flip₁ X i i j k]
  rw [tri0_down]
  simp [tri1,tri2,tri3,Frame.build,he]

lemma take3_sharp (i : Axis) {x : Space} (hx : direct.level 8 x) :
    en (take3 X i x) ≤ 3/2 * en x * T X i i := by
  obtain ⟨w,hw,he,hv⟩ := two_holes hx
  rw [← hv,← he,take3_make,take3_full,← tri_norm]
  exact make_sharp hw (tri0_level X i) (tri_fixed X i)

lemma local_sharp (i : Axis) :
    localTerm X i ≤ en (portion X i) / 4 + 3/2 * (T X i i * (N X - T X i i)) := by
  have he := (br_cs _ _).trans (mul_le_mul_of_nonneg_right
    (take3_sharp X i (portion_level X i)) (en_pos (put i (amp0 X))))
  rw [amp_rest] at he
  have ht : 0 ≤ T X i i := by rw [← tri_norm]; exact en_pos _
  have hx : 0 ≤ N X - T X i i := by rw [← amp_rest]; exact en_pos _
  have ha := en_pos (portion X i)
  apply le_of_sq_le_sq _ (by positivity)
  unfold localTerm
  linarith only [he,sq_nonneg (en (portion X i)/4 - 3/2 * (T X i i * (N X - T X i i)))]

theorem diagonal_sharp :
    4*wedgeSq X ≤ 3*∑ i, T X i i * (N X - T X i i) := by
  have he := Finset.sum_le_sum (s := Finset.univ) fun i _ => local_sharp X i
  rw [term_sum,Finset.sum_add_distrib,← Finset.sum_div,portion_mass,← Finset.mul_sum] at he
  linarith

end Fock

theorem wedge_three_quarters (X : Four) : 4*wedgeSq X ≤ 3*D X := by
  obtain ⟨g,hg,t,_,he⟩ := ordered_axes X
  have heq : ∀ i, T (changeAxes g X) i i = t i := by
    intro i
    change TM (changeAxes g X) i i = _
    rw [he,Matrix.diagonal_apply_eq]
  obtain ⟨_,hd,hw⟩ := change_data g hg X
  rw [← hw,← hd,(diagonal_defect he).2]
  simpa only [heq] using Fock.diagonal_sharp (changeAxes g X)

theorem quartic_five_fourths (X : Four) : 5*D X ≤ 4*P X := by
  rw [exterior_identity]
  linarith only [wedge_three_quarters X]

end MAAT
