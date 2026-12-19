import MAATSO10.ErasedAxis

/-! Scale a single axis, directly on subset coordinates. -/
noncomputable section
namespace MAAT.Fock
set_option maxHeartbeats 1300000

def dilate (X : Four) (j : Axis) (u : ℝ) : Four :=
  fun s => if j ∈ s.val then u*X s else X s

variable (X : Four) (j : Axis) (u : ℝ)

lemma dilate_erase : erased (dilate X j u) j = erased X j := by
  funext s
  by_cases h : j ∈ s.val <;> simp [erased,dilate,h]

lemma dilate_three (y : Space) :
    take3 (dilate X j u) j y = u • take3 X j y := by
  have he (b c d : Axis) : e (dilate X j u) j b c d = u*e X j b c d := by
    unfold e pick
    split <;> simp [dilate,mul_left_comm]
  simp only [take3,he,mul_smul,← Finset.smul_sum]
  exact smul_comm _ _ _

lemma amp_kept : put j (amp0 (dilate X j u)) = put j (amp0 X) := by
  apply keep_put
  intro y h
  rw [← erase_amp (dilate X j u) j y h,dilate_erase,erase_amp X j y h]

lemma oct_kept : put j (oct0 (dilate X j u)) = put j (oct0 X) := by
  apply keep_put
  intro y h
  rw [← erase_oct (dilate X j u) j y h,dilate_erase,erase_oct X j y h]

lemma br_eq (x y : Space) (h : ∀ z, br x z = br y z) : x = y := by
  funext s
  simpa [br,Pi.single_apply] using h (Pi.single s 1)

lemma amp_scaled : take j (amp0 (dilate X j u)) = u • take j (amp0 X) := by
  rw [amp0_down,amp0_down]
  apply br_eq
  intro y
  rw [br_smul,amp1_br,amp1_br,dilate_three,br_smul,mul_neg]

lemma oct_scaled : take j (oct0 (dilate X j u)) = u • take j (oct0 X) := by
  apply br_eq
  intro y
  have hp : put j (take j (put j y)) = put j y := by
    funext s; rw [put_take_at]; split
    · rfl
    · simp [put_at, *]
  rw [br_smul,adj,adj,br_flip,br_flip (put j y),incident_pair _ j _ hp,
    incident_pair X j _ hp,amp_kept,dilate_three,br_smul]
  ring

lemma scaled_apply {a b : Space} (h : put j a = put j b)
    (k : take j a = u • take j b) (s : Face) :
    a s = if j ∈ s then u*b s else b s := by
  by_cases hs : j ∈ s
  · have e := congrFun (congrArg (put j) k) s
    simpa only [map_smul,Pi.smul_apply,smul_eq_mul,put_take_at,if_pos hs] using e
  · have e := congrFun (congrArg (take j) h) s
    simpa only [take_put_at,if_neg hs] using e

theorem amp_dilate (s : Face) :
    amp0 (dilate X j u) s = if j ∈ s then u*amp0 X s else amp0 X s :=
  scaled_apply j u (amp_kept X j u) (amp_scaled X j u) s

theorem oct_dilate (s : Face) :
    oct0 (dilate X j u) s = if j ∈ s then u*oct0 X s else oct0 X s :=
  scaled_apply j u (oct_kept X j u) (oct_scaled X j u) s

theorem wedge_dilate (hu : u^2 ≤ 1) :
    u^2*wedgeSq X ≤ wedgeSq (dilate X j u) := by
  rw [← oct_norm,← oct_norm]
  simp only [en,br,Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [oct_dilate]
  split
  · exact le_of_eq (by ring)
  · simpa only [one_mul] using mul_le_mul_of_nonneg_right hu (mul_self_nonneg (oct0 X s))

theorem uniform_square (Y : Four) : wedgeSq Y ≤ 9/5*(N Y)^2 := by
  have h := Finset.sum_nonneg (s := Finset.univ)
    (fun i _ => sq_nonneg (T Y i i-2/5*N Y))
  simp only [sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.sum_mul,← Finset.mul_sum,axis_total,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at h
  have a := diagonal_sharp Y
  rw [diag_sum] at a
  norm_num [Axis] at h
  linarith only [a,h]

end MAAT.Fock
