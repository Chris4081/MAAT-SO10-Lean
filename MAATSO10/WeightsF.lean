import MAATSO10.Array3
import MAATSO10.Array4
import MAATSO10.Array8
import MAATSO10.PairBound
noncomputable section
namespace MAAT.Fock
variable (X : Four)

lemma amp_norm : en (amp0 X) = N X := by
  have he : (∑ a, ∑ b, ∑ c, ∑ d, en (amp4 X a b c d)) = 24 * N X := by
    simp only [amp4,en,br_empty,← pow_two]
    exact norm_ordered X
  simp only [amp3_mass,← Finset.mul_sum,amp2_mass,amp1_mass,amp0_mass] at he
  linarith

lemma amp_slice (i : Axis) : en (amp1 X i) = T X i i := by
  have he : (∑ b, ∑ c, ∑ d, en (amp4 X i b c d)) = 6 * T X i i := by
    simp only [amp4,en,br_empty,T,gram,slices,Fintype.sum_prod_type]; ring
  simp only [amp3_mass,← Finset.mul_sum,amp2_mass,amp1_mass] at he
  linarith

lemma tri_norm (i : Axis) : en (tri0 X i) = T X i i := by
  have he : (∑ b, ∑ c, ∑ d, en (tri3 X i b c d)) = 6 * T X i i := by
    simp only [tri3,en,br_full,T,gram,slices,Fintype.sum_prod_type]; ring
  simp only [tri2_mass,← Finset.mul_sum,tri1_mass,tri0_mass] at he
  linarith

lemma amp_rest (i : Axis) : en (put i (amp0 X)) = N X - T X i i := by
  have he := pyth i (amp0 X)
  rw [amp0_down,amp_norm,amp_slice] at he
  linarith

theorem oct_norm : en (oct0 X) = wedgeSq X := by
  have he : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, ∑ g, ∑ h, en (oct8 X a b c d e f g h)) =
      40320 * wedgeSq X := by
    simp only [oct8,en,br_empty,wedgeSq,Fintype.sum_prod_type,pow_two]; ring
  simp only [oct7_mass,oct6_mass,oct5_mass,oct4_mass,oct3_mass,oct2_mass,oct1_mass,
    oct0_mass,← Finset.mul_sum] at he
  linarith

def portion (i : Axis) := put i (oct1 X i)

lemma take_portion (i : Axis) : take i (portion X i) = oct1 X i := by
  have h : take i (take i (oct0 X)) = 0 := by
    funext s; by_cases h : i ∈ s <;> simp [take_at,h]
  rw [oct0_down] at h
  rw [portion,car',if_pos rfl,h,map_zero,sub_zero]

lemma portion_norm (i : Axis) : en (portion X i) = en (oct1 X i) := by
  unfold en
  conv_lhs => lhs; unfold portion
  rw [coadj,take_portion]

lemma portion_mass : ∑ i, en (portion X i) = 8 * wedgeSq X := by
  simp only [portion_norm,oct0_mass,oct_norm]

lemma portion_level (i : Axis) : direct.level 8 (portion X i) := by
  have hh := holes.lower (duality (oct1_level X i) (m := 3) rfl) i
  have other : ∑ j, take j (put j (portion X i)) = (↑(2:ℕ):ℝ) • portion X i := hh
  change ∑ j, put j (take j (portion X i)) = _
  simp only [car,if_true,Finset.sum_sub_distrib,other,Finset.sum_const,Finset.card_univ,
    Axis,Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ,← sub_smul]
  norm_num
end MAAT.Fock
