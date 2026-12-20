import Purity.Odd
noncomputable section
namespace MAAT.Fermion
set_option maxHeartbeats 2600000
def top4 (x : Four) : ℝ := ∑ i : Axis, if i.val < 4 then T x i i else 0
def profile (i j : Axis) : ℝ := if i=j then (if i.val<4 then 2/3 else 2/9) else 0
def mismatch (x : Four) := ∑ i, ∑ j, (T x i j - profile i j)^2

lemma profile_size : sqNorm profile = 56/27 := by
  have h (i : Axis) : ∑ j, (profile i j)^2 = if i.val<4 then (2/3:ℝ)^2 else (2/9:ℝ)^2 := by
    rw [Finset.sum_eq_single i]
    · simp [profile,ite_pow]
    · intro j _ hj
      simp [profile,Ne.symm hj]
    · simp
  unfold sqNorm
  simp only [h]
  norm_num [Axis,Fin.sum_univ_succ]

theorem occupation_gap (x : Four) (n : N x = 1) (p : p₁ x=7/54) :
    mismatch x = 8/9*(8/3-top4 x) := by
  have h (i : Axis) : ∑ j, (T x i j - profile i j)^2 =
      (∑ j, (T x i j)^2) + (∑ j, (profile i j)^2)
      - (4/9*T x i i+8/9*(if i.val<4 then T x i i else 0)) := by
    simp only [sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib]
    have g : (∑ j, 2*T x i j*profile i j) =
        4/9*T x i i+8/9*(if i.val<4 then T x i i else 0) := by
      rw [Finset.sum_eq_single i]
      · simp only [profile,if_true]
        split <;> ring
      · intro j _ hj
        simp [profile,Ne.symm hj]
      · simp
    rw [g]
    ring
  have tr := (purities x).1
  change 16*p₁ x = _ at tr
  rw [p] at tr
  unfold mismatch top4
  simp only [h,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,Fock.axis_total,n]
  unfold sqNorm at tr
  have a := profile_size
  unfold sqNorm at a
  linarith only [a,tr]

theorem occupation_cap (x : Four) (n : N x=1) (p : p₁ x=7/54) :
    top4 x ≤ 8/3 ∧ (top4 x = 8/3 ↔ T x = profile) := by
  have h := occupation_gap x n p
  have g : ∀ i, 0 ≤ ∑ j, (T x i j - profile i j)^2 :=
    fun i => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have ge : 0 ≤ mismatch x := Finset.sum_nonneg fun i _ => g i
  refine ⟨by linarith only [ge,h],?_⟩
  constructor
  · intro ht
    have z : mismatch x = 0 := by linarith only [h,ht]
    funext i j
    have f := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => g k)).mp z i (Finset.mem_univ _)
    have k := (Finset.sum_eq_zero_iff_of_nonneg
      (fun l _ => sq_nonneg (T x i l-profile i l))).mp f j (Finset.mem_univ _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp k)
  · intro e
    unfold mismatch at h
    simp only [e,sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
      Finset.sum_const_zero] at h
    linarith

theorem scalar_cut_on_model (x : Four) (n : N x=1) (p : p₁ x=7/54)
    (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (mass : a+b+c+d=1) (occ : 4*a+2*b+d=top4 x) (t : top4 x = 8/3)
    (w : wedgeSq x ≤ 4*a*c + 8*b*Real.sqrt (a*c/3)+4/3*b^2 + 6*b*d +
      4*b*c + 4*d*Real.sqrt (b*c) + d^2) :
    p₂ x+d/324 ≤ 89/972 ∧ (p₂ x=89/972 → d=0 ∧ b=1/3) := by
  have h := odd_extension a b c d _ ha hb hc hd mass (occ.trans t) w
  exact ⟨by linarith only [h.1,p,(identities x n).2],fun eq => h.2 ((full_reduction x n p).2.mp eq)⟩

end MAAT.Fermion
