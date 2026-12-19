import MAATSO10.NinthLimit

/-! A stronger test. Delete an axis from the field before using the
nine-dimensional inequality. Keep the loss of norm and of occupation. -/
noncomputable section
namespace MAAT.Fock
set_option maxHeartbeats 450000

def erased (X : Four) (j : Axis) : Four := fun s => if j ∈ s.val then 0 else X s

variable (X : Four) (j : Axis)

lemma erase_e (a b c d : Axis) :
    e (erased X j) a b c d =
      if j ∈ ({a,b,c,d} : Finset Axis) then 0 else e X a b c d := by
  by_cases h : j ∈ ({a,b,c,d} : Finset Axis) <;> simp [e,pick,erased,h]

lemma erase_axis (i : Axis) : T (erased X j) i i ≤ T X i i := by
  apply div_le_div_of_nonneg_right _ (by norm_num : (0:ℝ) ≤ 6)
  apply Finset.sum_le_sum
  intro k _
  simp only [slices,erase_e]
  split <;> simp [mul_self_nonneg]

lemma erase_self : T (erased X j) j j = 0 := by
  simp [T,gram,slices,erase_e]

lemma erase_eat (y : Space) (hy : take j y = 0) : eat (erased X j) y = eat X y := by
  unfold eat
  apply congrArg (fun x : Space => (24:ℝ)⁻¹ • x)
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  rw [erase_e]
  split
  · next h =>
      simp only [Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl|rfl|rfl|rfl
      · rw [take_take j b,take_take j c,take_take j d,hy]; simp
      · rw [take_take j c,take_take j d,hy]; simp
      · rw [take_take j d,hy]; simp
      · rw [hy]; simp
  · rfl

lemma erase_amp (y : Space) (hy : take j y = 0) :
    br (amp0 (erased X j)) y = br (amp0 X) y := by
  rw [amp_br,amp_br,erase_eat X j y hy]

lemma erase_oct (y : Space) (hy : take j y = 0) :
    br (oct0 (erased X j)) y = br (oct0 X) y := by
  have he : take j (eat X y) = 0 := by rw [← eat_take,hy]; simp [eat]
  rw [oct_br,oct_br,erase_eat X j y hy,br_flip,erase_amp X j _ he,br_flip]

lemma keep_put (u v : Space) (h : ∀ y, take j y = 0 → br u y = br v y) :
    put j u = put j v := by
  funext s
  have p := h (take j (Pi.single s 1)) (by
    funext t; by_cases h : j ∈ t <;> simp [take_at,h])
  rw [br_flip,adj,br_flip v,adj] at p
  simpa [br,Pi.single_apply] using p

theorem erase_norm : N (erased X j) = N X - T X j j := by
  have h := amp_rest (erased X j) j
  rw [keep_put j _ _ (erase_amp X j),amp_rest,erase_self,sub_zero] at h
  exact h.symm

theorem erase_wedge :
    wedgeSq (erased X j) = wedgeSq X - en (portion X j) := by
  have h := slice_complement (erased X j) j
  have p := incident (erased X j) j
  rw [erase_self] at p
  rw [keep_put j _ _ (erase_oct X j),slice_complement] at h
  linarith only [p,h,en_pos (portion (erased X j) j)]

lemma axis_total (Y : Four) : ∑ i, T Y i i = 4*N Y := by
  exact trace_TM Y

lemma erase_loss {a : ℝ} (ha : ∀ i, T X i i ≤ a) :
    (∑ i, (T X i i)^2) - (∑ i, (T (erased X j) i i)^2) ≤ 6*a*T X j j := by
  let t := T X j j
  let B := erased X j
  have loss (i : Axis) :
      (T X i i)^2-(T B i i)^2 ≤ (2*a-2*t/3)*(T X i i-T B i i)+t^2/9 +
        (if i=j then t^2-(2*a-2*t/3)*t-t^2/9 else 0) := by
    by_cases h : i=j
    · subst i
      rw [if_pos rfl,show T B j j = 0 from erase_self X j]
      unfold t
      linarith
    rw [if_neg h]
    have hh : T B i i ≤ T X i i := erase_axis X j i
    linarith only [mul_nonneg (sub_nonneg.mpr (ha i)) (sub_nonneg.mpr hh),
      sq_nonneg (T X i i - T B i i - t/3)]
  have sum := Finset.sum_le_sum (s := Finset.univ) fun i _ => loss i
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_ite_eq',
    Finset.mem_univ,if_true,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,← Finset.mul_sum,axis_total] at sum
  unfold B t at sum
  rw [erase_norm] at sum
  norm_num at sum
  linarith only [sum]

lemma diag_sum (Y : Four) :
    ∑ i, T Y i i*(N Y-T Y i i) = 4*(N Y)^2-∑ i, (T Y i i)^2 := by
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,axis_total,pow_two]
  ring

theorem erase_bound {a : ℝ} (ha : ∀ i, T X i i ≤ a) :
    2*(wedgeSq X-en (portion X j)) ≤
      (∑ i, T X i i*(N X-T X i i))-(8*N X-6*a)*T X j j+4*(T X j j)^2 := by
  have h := codimension (erased X j) j
  have p := incident (erased X j) j
  rw [erase_self,erase_wedge,diag_sum,erase_norm] at h
  rw [erase_self] at p
  rw [diag_sum]
  linarith only [erase_loss X j ha,h,p]

theorem erase_spectral {t : Axis → ℝ} (h : TM X = Matrix.diagonal t) (ht : Antitone t) :
    2*(wedgeSq X-en (portion X j)) ≤ D X-(8*N X-6*t 0)*t j+4*(t j)^2 := by
  have e (i : Axis) : T X i i = t i := by
    change TM X i i = _
    rw [h,Matrix.diagonal_apply_eq]
  have b := erase_bound X j (a := t 0) fun i => by rw [e]; exact ht (Fin.zero_le i)
  simp_rw [e] at b
  rw [(diagonal_defect h).2]
  exact b

theorem trial_impossible (h : TM X = Matrix.diagonal Cone.trialT) (hn : N X = 1)
    (hp : P X = 2) : False := by
  have ht : Antitone Cone.trialT := Cone.trial_axis.1.ord
  have b := erase_spectral X 9 h ht
  have p := incident X 9
  have hv : T X 9 9 = Cone.trialT 9 := by
    change TM X 9 9 = _
    rw [h,Matrix.diagonal_apply_eq]
  rw [hv,hn] at p
  have d := (diagonal_defect h).2
  rw [Cone.sum_axes,hn] at d
  rw [hn] at b
  rw [exterior_identity] at hp
  norm_num [Cone.trialT] at p b d
  linarith only [d,hp,p,b]

end MAAT.Fock
