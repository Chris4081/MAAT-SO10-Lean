import MAATSO10.Portion
import MAATSO10.Spectral
import MAATSO10.Exterior
noncomputable section
namespace MAAT
namespace Fock

lemma br_build (n : ℕ) (A : Axis → Space) (y : Space) :
    br (direct.build n A) y = ((n:ℝ)+1)⁻¹ * ∑ i, br (A i) (take i y) := by
  rw [Frame.build,br_smul,br_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => (coadj i (A i) y).trans (br_flip _ _)

lemma inner4 (X : Four) (i a b c : Axis) :
    br (amp0 X) (oct4 X i a b c) = (24:ℝ)⁻¹ *
    ∑ d, ∑ f, ∑ g, ∑ h, e X d f g h * wedge X (i,a,b,c,d,f,g,h) := by
  simp only [amp0,br_build,oct4_down]
  simp only [amp1,br_build,oct5_down]
  simp only [amp2,br_build,oct6_down]
  simp only [amp3,br_build,oct7_down,amp4,oct8,br_empty,← Finset.mul_sum]
  norm_num; ring

theorem term_sum (X : Four) : ∑ i, localTerm X i = 4 * wedgeSq X := by
  rw [norm_shuffle,ip_comm]
  simp only [localTerm,take3,br_smul,br_sum,local_pair,inner4,ip,Fintype.sum_prod_type,
    block,Finset.mul_sum,Finset.sum_div]
  simp_rw [← Fintype.sum_prod_type']
  refine Finset.sum_congr rfl fun ⟨i,a,b,c,d,f,g,h⟩ _ => ?_
  ring

theorem diagonal_wedge (X : Four) :
    wedgeSq X ≤ ∑ i, T X i i * (N X - T X i i) := by
  have he := Finset.sum_le_sum (s := Finset.univ) fun i _ => local_bound X i
  rw [term_sum,Finset.sum_add_distrib,← Finset.sum_div,portion_mass,← Finset.mul_sum] at he
  linarith

end Fock

theorem wedge_le_defect (X : Four) : wedgeSq X ≤ D X := by
  obtain ⟨g,hg,t,_,he⟩ := ordered_axes X
  have heq : ∀ i, T (changeAxes g X) i i = t i := by
    intro i
    change TM (changeAxes g X) i i = _
    rw [he,Matrix.diagonal_apply_eq]
  obtain ⟨_,hd,hw⟩ := change_data g hg X
  rw [← hw,← hd,(diagonal_defect he).2]
  simpa only [heq] using Fock.diagonal_wedge (changeAxes g X)

theorem quartic_bounds (X : Four) : P X ≥ D X ∧ D X ≥ 0 :=
  ⟨(exterior_iff X).mpr (wedge_le_defect X),D_nonneg X⟩
end MAAT
