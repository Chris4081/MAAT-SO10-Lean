import MAATSO10.Eleven

/-! A joint bound that retains the seven head incidences L. -/
noncomputable section
namespace MAAT.Fock.Tail
set_option maxHeartbeats 2600000

lemma joint_residual {b c u v : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (pairs : 3*u ≤ 4*b^2)
    (test : ∀ t : ℝ, 0 ≤ t → 5*(u+t*v) ≤ 9*(b+t*c)^2) :
    84/5*u+72/5*v ≤ 24*(b+c)*(b+2*c) := by
  rcases le_or_gt c (0.2*b) with h|k
  · linarith only [pairs,test 5 (by norm_num),sq_nonneg b,
      mul_nonneg hc (sub_nonneg.mpr h),mul_nonneg hb hc]
  rcases le_or_gt c b with h|l
  · linarith only [pairs,test 2 (by norm_num),sq_nonneg b,
      mul_nonneg (sub_nonneg.mpr k.le) (sub_nonneg.mpr h),
      mul_nonneg hb (sub_nonneg.mpr k.le),mul_nonneg hb (sub_nonneg.mpr h)]
  · linarith only [pairs,test 1 (by norm_num),sq_nonneg b,sq_nonneg c,
      mul_nonneg hb (sub_nonneg.mpr l.le)]

theorem joint_all (X : Four) : 13*wedgeSq X - L X ≤ 24*N X*H X := by
  obtain ⟨_,hb,hc,hd⟩ := bounds X
  have residual := joint_residual hb hc (pairs X) (fun _ hv => rest_bound X hv)
  rw [total,tail]
  linarith only [weight X,count X,one X,two X,three X,
    young X (j:=2) (by decide) (5/7) (by norm_num),
    young X (j:=3) (by decide) (5/4) (by norm_num),
    residual,mul_nonneg hb hd,mul_nonneg hc hd,sq_nonneg (d X)]

theorem fourth_axis (X : Four) :
    7*wedgeSq X ≤ 24*N X*H X+6*T X 6 6*(N X-T X 6 6) := by
  have p := MAAT.Cone.profile X
  have h := joint_all X
  unfold L at h
  linarith only [h,(p.2 0).2.1,(p.2 1).2.1,(p.2 2).2.1,(p.2 3).2.1,
    (p.2 4).2.1,(p.2 5).2.1,incident X 6]

end MAAT.Fock.Tail
