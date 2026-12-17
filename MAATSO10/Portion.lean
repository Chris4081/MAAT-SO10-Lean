import MAATSO10.WeightsF
noncomputable section
namespace MAAT.Fock
variable (X : Four)

def makeLin (w : Coeff) : Op where
  toFun := make w
  map_add' x y := by simp [make,rowTake,smul_add,Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [make,rowTake,map_smul,map_sum,Finset.smul_sum,RingHom.id_apply]
    simp only [smul_smul,mul_comm,mul_assoc]

def take3 (i : Axis) (x : Space) :=
  (6:ℝ)⁻¹ • ∑ a, ∑ b, ∑ c, e X i a b c • take a (take b (take c x))

lemma take3_make (w : Coeff) (i : Axis) (x : Space) :
    take3 X i (make w x) = make w (take3 X i x) := by
  change _ = makeLin w _
  simp only [take3,map_smul,map_sum,take_make]
  rfl

lemma take3_full (i : Axis) : take3 X i full = tri0 X i := by
  simp only [tri0,tri1,tri2,tri3,Frame.build,holes,map_smul,map_sum,← Finset.smul_sum]
  norm_num [smul_smul,take3]

theorem take3_bound (i : Axis) {x : Space} (hx : direct.level 8 x) :
    en (take3 X i x) ≤ 2 * en x * T X i i := by
  obtain ⟨w,hw,he,hv⟩ := two_holes hx
  rw [← hv,← he,take3_make,take3_full,← tri_norm]
  exact make_bound hw (tri0_level X i)

def localTerm (i : Axis) := br (take3 X i (portion X i)) (put i (amp0 X))

theorem local_bound (i : Axis) :
    localTerm X i ≤ en (portion X i) / 4 + 2 * (T X i i * (N X - T X i i)) := by
  have he := (br_cs _ _).trans (mul_le_mul_of_nonneg_right
    (take3_bound X i (portion_level X i)) (en_pos (put i (amp0 X))))
  rw [amp_rest] at he
  have ht : 0 ≤ T X i i := by rw [← tri_norm]; exact en_pos _
  have hx : 0 ≤ N X - T X i i := by rw [← amp_rest]; exact en_pos _
  have ha := en_pos (portion X i)
  apply le_of_sq_le_sq _ (by positivity)
  unfold localTerm
  linarith only [he,sq_nonneg (en (portion X i)/4 - 2 * (T X i i * (N X - T X i i)))]

lemma reverse_order (i a b c : Axis) (x : Space) :
    take i (take a (take b (take c x))) = take c (take b (take a (take i x))) := by
  rw [take_take i a,take_take i b,take_take i c]
  simp only [map_neg,neg_neg]
  rw [take_take a b (take c (take i x)),take_take a c,map_neg,take_take b c]
  simp only [neg_neg]

lemma local_pair (i a b c : Axis) :
    br (take a (take b (take c (portion X i)))) (put i (amp0 X)) =
      br (amp0 X) (oct4 X i a b c) := by
  rw [br_flip,coadj,reverse_order,take_portion,oct1_down,oct2_down,oct3_down,br_flip]
end MAAT.Fock
