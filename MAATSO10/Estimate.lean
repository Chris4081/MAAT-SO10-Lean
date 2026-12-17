import MAATSO10.Spectral
import MAATSO10.Normal
noncomputable section
namespace MAAT

def wedgeSlice (X : Four) (i : Axis) : ℝ :=
  (∑ z : Axis × Axis × Axis × Axis × Axis × Axis × Axis, (wedge X (i,z))^2) / 5040

theorem wedge_trace (X : Four) : ∑ i, wedgeSlice X i = 8*wedgeSq X := by
  simp only [wedgeSlice,wedgeSq,Fintype.sum_prod_type,← Finset.sum_div]; ring

/-- Open transfer step on the nine-plane. A represents the contracted
three-form, B the Hodge dual of the complementary four-form. The chosen
unit two-form is dual to the normalized seven-form (arbitrary if zero). -/
def HodgeTransfer : Prop :=
  ∀ (X : Four) (i : Axis), ∃ (p : NormalPairing) (A B : Sub9 → ℝ),
    mass9 3 A = T X i i ∧ mass9 5 B = N X - T X i i ∧
    wedgeSlice X i = 4*(∑ s ∈ sets9 5, p.product A s * B s)^2

theorem mixed_estimate (h : HodgeTransfer) (X : Four) (i : Axis) :
    wedgeSlice X i ≤ 8*(T X i i * (N X - T X i i)) := by
  obtain ⟨p,A,B,ha,hb,hc⟩ := h X i
  have he := p.pairing_bound A B
  rw [ha,hb] at he
  rw [hc]; linarith only [he]

theorem wedge_bound (h : HodgeTransfer) (X : Four) : wedgeSq X ≤ D X := by
  obtain ⟨g,hg,t,_,he⟩ := ordered_axes X
  let Y := changeAxes g X
  have heq : ∀ i, T Y i i = t i := by
    intro i
    change TM (changeAxes g X) i i = _
    rw [he,Matrix.diagonal_apply_eq]
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => mixed_estimate h Y i
  simp only [heq, ← Finset.mul_sum,wedge_trace] at hs
  obtain ⟨_,hd,hw⟩ := change_data g hg X
  rw [← hw,← hd,(diagonal_defect he).2]
  exact le_of_mul_le_mul_left hs (by norm_num : (0:ℝ) < 8)

theorem estimate (h : HodgeTransfer) (X : Four) : P X ≥ D X ∧ D X ≥ 0 :=
  ⟨(exterior_iff X).mpr (wedge_bound h X),D_nonneg X⟩
end MAAT
