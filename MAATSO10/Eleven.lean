import MAATSO10.TailEstimates

/-! The two independent exclusions, and an improved quadratic correction.
No assumption of a maximizing simple blade or of diagonality. -/
noncomputable section
namespace MAAT.Fock.Tail
open MAAT.Cone MAAT.Heavy
set_option maxHeartbeats 2600000

theorem joint (X : Four) (small : 2*H X ≤ N X) :
    L X - 6*wedgeSq X ≤ m X 1 ∧ m X 1 ≤ 4*(N X-H X)*H X := by
  obtain ⟨_,hb,hc,hd⟩ := bounds X
  exact ⟨Eleventh.overlap _ _ _ _ _ (weight X) (count X) (positive 3 _),
    (one X).trans (Eleventh.first _ _ _ _ _ _ hb hc hd (total X) (tail X) small)⟩

theorem cloud (X : Four) : wedgeSq X ≤ 4*N X*H X - 2/5*(H X)^2 := by
  obtain ⟨ha,hb,hc,hd⟩ := bounds X
  refine Eleventh.tailBound _ _ _ _ _ _ _ _ (p X 2/4) (p X 3/4) (wedgeSq (rest X 1))
    ha hb hc hd (total X) (tail X) (one X) ?_ ?_ ?_ ?_
  · linarith only [two X]
  · linarith only [three X]
  · rw [scaled_rest]
    linarith only [weight X,young X (j:=2) (by decide) 1 (by norm_num),
      young X (j:=3) (by decide) 1 (by norm_num)]
  · rw [scaled_rest]
    linarith only [rest_bound X (v:=1) (by norm_num),mul_nonneg hb hd,mul_nonneg hc hd,
      sq_nonneg (d X)]

theorem joint_rejected {X : Four} (hn : N X = 1) (hh : H X = 0.126)
    (hw : wedgeSq X = 0.71) (hl : L X = 7*0.709) : False := by
  obtain ⟨lo,hi⟩ := joint X (by rw [hn,hh]; norm_num)
  rw [hn,hh] at hi
  exact Eleventh.jointTest _ _ _ (by rw [hw]; norm_num) (by rw [hl]; norm_num)
    lo (by linarith only [hi])

theorem spectrum_rejected {X : Four} (hn : N X = 1) (hh : H X = 0.126) :
    wedgeSq X ≤ 0.4976496 ∧ wedgeSq X < 0.71 := by
  have t := Eleventh.spectrumTest (wedgeSq X) (H X) (by rw [hh]; norm_num)
    (by simpa only [hn] using cloud X)
  constructor <;> linarith only [t.1,t.2]

lemma correction {b c u v : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (pairs : 3*u ≤ 4*b^2)
    (test : ∀ t : ℝ, 0 ≤ t → 5*(u+t*v) ≤ 9*(b+t*c)^2) :
    2*u+3/2*v ≤ 2.8*b^2+7.2*b*c+3.2*c^2 := by
  rcases le_or_gt c (0.1*b) with h|k
  · linarith only [pairs,test 6 (by norm_num),sq_nonneg b,
      mul_nonneg hc (sub_nonneg.mpr h),mul_nonneg hb hc]
  rcases le_or_gt c (0.25*b) with h|l
  · linarith only [pairs,test 3 (by norm_num),sq_nonneg b,
      mul_nonneg (sub_nonneg.mpr k.le) (sub_nonneg.mpr h),
      mul_nonneg hb (sub_nonneg.mpr k.le),mul_nonneg hb (sub_nonneg.mpr h)]
  rcases le_or_gt c (0.4*b) with h|p
  · linarith only [pairs,test 1.5 (by norm_num),sq_nonneg b,
      mul_nonneg (sub_nonneg.mpr l.le) (sub_nonneg.mpr h),
      mul_nonneg hb (sub_nonneg.mpr l.le),mul_nonneg hb (sub_nonneg.mpr h)]
  · linarith only [pairs,test 1 (by norm_num),sq_nonneg b,sq_nonneg c,
      mul_nonneg hb (sub_nonneg.mpr p.le)]

theorem strengthened (X : Four) : wedgeSq X ≤ 4*N X*H X - 6/5*(H X)^2 := by
  obtain ⟨_,hb,hc,hd⟩ := bounds X
  have residual := correction hb hc (pairs X) (fun _ hv => rest_bound X hv)
  rw [total,tail]
  linarith only [weight X,one X,two X,three X,young X (j:=2) (by decide) 1 (by norm_num),
    young X (j:=3) (by decide) 2 (by norm_num),residual,mul_nonneg hb hd,
    mul_nonneg hc hd,sq_nonneg (d X)]

theorem new_test {X : Four} (hn : N X = 1) (hw : wedgeSq X = 0.71) :
    0.188 < H X := by
  have h := strengthened X
  rw [hn,hw] at h
  by_contra! h0
  linarith only [h,h0,sq_nonneg (H X-0.188)]

end MAAT.Fock.Tail

namespace MAAT.Cone
open Fock
open scoped Matrix

theorem last_three {X : Four} {g : Rotation} (hg : g*gᵀ = 1)
    {t : Axis → ℝ} (he : TM (changeAxes g X) = Matrix.diagonal t) :
    wedgeSq X ≤ 4*N X*(t 7+t 8+t 9) - 6/5*(t 7+t 8+t 9)^2 := by
  have h := Tail.strengthened (changeAxes g X)
  have e (i : Axis) : T (changeAxes g X) i i = t i := by
    change TM (changeAxes g X) i i = _
    rw [he,Matrix.diagonal_apply_eq]
  rw [Tail.H,e,e,e,(change_data g hg X).2.2,oN _ hg] at h
  exact h

theorem further_impossible {X : Four} {g : Rotation} (hg : g*gᵀ = 1)
    (he : TM (changeAxes g X) = Matrix.diagonal Further.occ)
    (hn : N X = Further.n) (hw : wedgeSq X = Further.W₁) : False := by
  have y := last_three hg he
  rw [hn,hw] at y
  norm_num [Further.occ,Further.W₁,Further.n] at y

end MAAT.Cone
