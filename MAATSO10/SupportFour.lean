import MAATSO10.Spectral
noncomputable section
namespace MAAT

def first : Blade := ⟨{0,1,2,3},by decide⟩
lemma outside {s : Blade} (hs : s ≠ first) : ∃ i ∈ s.val, 4 ≤ i.val := by
  by_contra! h
  have sub : s.val ⊆ first.val := by
    intro i hi
    have le := h i hi
    change i ∈ ({0,1,2,3} : Finset Axis)
    fin_cases i <;> first | decide | contradiction
  exact hs (Subtype.ext (Finset.eq_of_subset_of_card_le sub (by rw [s.property,first.property])))

theorem unit_single : unitBlade = Pi.single first 1 := by
  funext s
  rw [Pi.single_apply]
  by_cases hs : s = first
  · rw [if_pos hs,hs]
    change (simpleCoeff (∑ i ∈ first.val, wt i) : ℝ) = 1
    rw [show (∑ i ∈ first.val, wt i) = 15 by decide]; norm_num [simpleCoeff]
  rw [if_neg hs]
  obtain ⟨i,hi,hle⟩ := outside hs
  have le : 16 ≤ ∑ j ∈ s.val, wt j := by
    refine le_trans (b := wt i) ?_ (Finset.single_le_sum (f := wt) (fun _ _ => Nat.zero_le _) hi)
    exact Nat.pow_le_pow_right (by decide : 0 < 2) hle
  simp [unitBlade,integerForm,simpleCoeff,show (∑ j ∈ s.val, wt j) ≠ 15 by omega]

theorem vanish_off {X : Four} {i : Axis} (h : T X i i = 0)
    (s : Blade) (hs : i ∈ s.val) : X s = 0 := by
  have hh : (s.val.erase i).card = 3 := by rw [Finset.card_erase_of_mem hs,s.property]
  obtain ⟨b,c,d,_,_,_,he⟩ := Finset.card_eq_three.mp hh
  have ht : ({i,b,c,d} : Finset Axis) = s.val := by rw [← he,Finset.insert_erase hs]
  have hw : ({i,b,c,d} : Finset Axis).card = 4 := ht.symm ▸ s.property
  have hz : (∑ r, (slices X i r)^2) = 0 := by
    simp only [T,gram,div_eq_zero_iff,OfNat.ofNat_ne_zero,or_false] at h
    simpa only [pow_two] using h
  have hm := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hz
    (b,c,d) (Finset.mem_univ _)
  have heq : (⟨{i,b,c,d},hw⟩ : Blade) = s := Subtype.ext ht
  simpa only [slices,e,pick,dif_pos hw,mul_pow,← Int.cast_pow,sign_unit i b c d hw,
    Int.cast_one,one_mul,heq,sq_eq_zero_iff] using hm

open Matrix
theorem diagonal_simple {v : ℝ} (hv : 0 < v) {X : Four} {t : Axis → ℝ}
    (h : TM X = Matrix.diagonal t) (ht : Antitone t) (hd : D X = 0) (hn : N X = v^2) :
    ∃ r : ℝ, r^2 = 1 ∧ X = r • X₀ v := by
  have hx : X = X first • unitBlade := by
    rw [unit_single]
    funext s
    by_cases hs : s = first
    · simp [hs]
    obtain ⟨i,hi,hle⟩ := outside hs
    have hz : T X i i = 0 := by
      change TM X i i = 0
      rw [h,Matrix.diagonal_apply_eq]
      exact zero_tail h ht hd (by rw [hn]; positivity) i hle
    simp [hs,vanish_off hz s hi]
  have he := congrArg N hx
  rw [hn,N_scale,unit_data.1,mul_one] at he
  refine ⟨X first / v,by rw [div_pow,← he,div_self (by positivity)],?_⟩
  rw [X₀,smul_smul,div_mul_cancel₀ _ hv.ne']
  exact hx
end MAAT
