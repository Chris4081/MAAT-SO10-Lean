import Upper96.Improved

noncomputable section
namespace MAAT.Fock.Cap
open MAAT.Cone MAAT.Fock.Tail MAAT.Fock.Cut MAAT.Fock.Rigidity
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def S (X : Four) := sqNorm (T X)
def center (X : Four) : Four := (∑ i, T X i i • part X i true) - S X • X
def weightedOp (X : Four) (v : Space) := ∑ i, T X i i • mask i v
def J (X : Four) := br (weightedOp X (oct0 X)) (oct0 X)
def V (X : Four) := N (center X)

lemma self_mix (X : Four) : mix X X = (2:ℝ) • oct0 X := by
  unfold mix
  rw [← two_smul ℝ X,oct_times]
  module

lemma hit_mix (X : Four) (i : Axis) : mix (part X i true) X = mask i (oct0 X) := by
  have b : Pure (part X i true) i true := by intro s hs; simp [part_at,hs]
  have z : part (part X i true) i false = 0 := b.other
  funext s
  by_cases h : i ∈ s
  · rw [mix_hit _ _ h,z,zero_mix,b.part_eq,Pi.zero_apply,zero_add,mix_comm,mask,if_pos h,oct_hit _ h]
  · rw [mix_miss _ _ h,z,zero_mix,mask,if_neg h];rfl

lemma center_amp (X : Four) :
    amp0 (center X) = weightedOp X (amp0 X)-S X • amp0 X := by
  have add : ∀ s : Finset Axis, amp0 (∑ i ∈ s, T X i i • part X i true) =
      ∑ i ∈ s, T X i i • mask i (amp0 X) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      simpa using amp_times 0 X
    | @insert i s h ih =>
      have he : amp0 (part X i true) = mask i (amp0 X) := by
        funext a; simp [amp_part,mask]
      rw [Finset.sum_insert h,Finset.sum_insert h,amp_plus,amp_times,he,ih]
  unfold center weightedOp
  rw [sub_eq_add_neg,← neg_smul,amp_plus,add,amp_times,neg_smul,sub_eq_add_neg]

lemma center_mix (X : Four) :
    mix (center X) X = weightedOp X (oct0 X) - (2*S X) • oct0 X := by
  have add : ∀ s : Finset Axis, mix (∑ i ∈ s, T X i i • part X i true) X =
      ∑ i ∈ s, T X i i • mask i (oct0 X) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty,zero_mix]
    | @insert i s h ih =>
      rw [Finset.sum_insert h,Finset.sum_insert h,mix_add,mix_times,hit_mix,ih]
  unfold center weightedOp
  rw [sub_eq_add_neg,← neg_smul,mix_add,add,mix_times,self_mix,neg_smul,smul_smul,
    mul_comm (S X),sub_eq_add_neg]

lemma tangent {X : Four} {t : Axis → ℝ} (hd : TM X=Matrix.diagonal t) (hn : N X=1) :
    br (amp0 (center X)) (amp0 X) = 0 := by
  have h : S X = ∑ i, (T X i i)^2 := by
    have e := diag_natural hd
    unfold diagD D at e
    unfold S
    linarith only [e]
  rw [center_amp,br_sub,br_smul,← en,amp_norm,hn,h,weightedOp,br_sum]
  simp only [br_smul,← one_mass,pow_two,mul_one,sub_self]

lemma capJ (X : Four) (hn : N X=1) : J X ≤ 4*wedgeSq X := by
  have b (i : Axis) : br (mask i (oct0 X)) (oct0 X) ≤ wedgeSq X := by
    rw [← oct_norm]
    unfold en br
    apply Finset.sum_le_sum
    intro s _
    unfold mask
    split <;> simp [mul_self_nonneg]
  rw [J,weightedOp,br_sum]
  calc
    _ ≤ ∑ i, T X i i * wedgeSq X := by
      apply Finset.sum_le_sum
      intro i _
      rw [br_smul]
      exact mul_le_mul_of_nonneg_left (b i) (contraction_diagonal _ _).1
    _ = _ := by rw [← Finset.sum_mul,axis_total,hn,mul_one]

theorem nonsingular (X : Four) (hn : N X=1) (s : S X=56/27) (hw : 0 < wedgeSq X) :
    0 < V X := by
  by_contra! h
  have zero : V X = 0 := le_antisymm h (MAAT.Heavy.nn _)
  have ex : center X=0 := by
    apply MAAT.Heavy.n_eq_zero
    exact zero
  have q := congrArg (fun y => br y (oct0 X)) (center_mix X)
  dsimp only at q
  rw [ex,zero_mix,br_zero,br_sub,br_smul,← en,oct_norm,← J] at q
  have d : S X+S X ≤ 4 := by
    apply le_of_mul_le_mul_right _ hw
    linarith only [q,capJ X hn]
  exact Upper96.singular _ _ _ s rfl rfl d

end MAAT.Fock.Cap
