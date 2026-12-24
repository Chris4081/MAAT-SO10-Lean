import BFProj.Common
import Global.Support

/-! Two support lines for the common C-square and CF projections.
No hypothesis about W minus the odd contribution is needed. -/
noncomputable section
namespace Joint91
open BFProj FourCut
set_option maxHeartbeats 4200000

theorem weighted (q g k β i j s t σ H K B : ℝ)
    (norm : s^2+t^2=1) (ip : i^2 ≤ 1/2) (cap : i^2+j^2 ≤ 3/2)
    (pr : q ≤ k*s^2+β*t^2) (cf : g^2 ≤ (i*s+j*t)^2)
    (kp : k ≤ K) (bp : β ≤ B) (ord : B ≤ K) (hk : K < H)
    (sp : 0 ≤ σ) (det : σ*((H-B)/2+(H-K)) ≤ (H-K)*(H-B)) :
    q + σ*g^2 ≤ H := by
  let a := H-K
  let b := H-B
  have ha : 0 < a := sub_pos.mpr hk
  have hb : a ≤ b := sub_le_sub_left ord H
  have hbp := ha.trans_le hb
  have cost : b*i^2+a*j^2 ≤ b/2+a := by
    linarith only [mul_le_mul_of_nonneg_left ip (sub_nonneg.mpr hb),
      mul_le_mul_of_nonneg_left cap ha.le]
  have budget : σ*(b*i^2+a*j^2) ≤ a*b :=
    (mul_le_mul_of_nonneg_left cost sp).trans det
  have paid : σ*(i*s+j*t)^2 ≤ a*s^2+b*t^2 := by
    apply le_of_mul_le_mul_left _ (mul_pos ha hbp)
    linarith only [mul_le_mul_of_nonneg_right budget
      (show 0 ≤ a*s^2+b*t^2 by positivity),
      mul_nonneg sp (sq_nonneg (b*i*t-a*j*s))]
  unfold a b at paid
  linarith only [paid,pr,mul_le_mul_of_nonneg_left cf sp,
    mul_le_mul_of_nonneg_right kp (sq_nonneg s),mul_le_mul_of_nonneg_right bp (sq_nonneg t),
    congrArg (fun z => H*z) norm]

theorem capK (z : ℝ) (hz : 0 ≤ z) (hu : z ≤ 1/3) :
    (Real.sqrt z+Real.sqrt (4-3*z))/2 ≤ 1.155 := by
  have b := Real.sq_sqrt (show 0 ≤ 4-3*z by linarith)
  linarith only [Real.sq_sqrt hz,b,sq_nonneg (Real.sqrt z-0.577),
    sq_nonneg (Real.sqrt (4-3*z)-1.731)]

theorem common1 (q g : ℝ) (h : Common q g) : q+0.085*g^2 ≤ 1.211 := by
  obtain ⟨z,k,β,s,t,i,j,hz,hu,rfl,rfl,n,ip,cap,p,c⟩ := h
  have l := Real.sq_sqrt hz
  have r := Real.sq_sqrt (show 0 ≤ 4-3*z by linarith)
  have e := Real.sq_sqrt (show 0 ≤ 1-2*z by linarith)
  rcases le_or_gt z 0.16 with h|h
  · apply weighted _ _ _ _ _ _ _ _ _ _ 1.139 1 n ip cap p c
    · linarith only [h,l,r,sq_nonneg (Real.sqrt z-0.4),sq_nonneg (Real.sqrt (4-3*z)-1.876)]
    · linarith only [hz,e,sq_nonneg (Real.sqrt (1-2*z)-1)]
    all_goals norm_num
  apply weighted _ _ _ _ _ _ _ _ _ _ 1.155 0.825 n ip cap p c (capK _ hz hu)
  · linarith only [h,e,sq_nonneg (Real.sqrt (1-2*z)-0.825)]
  all_goals norm_num

theorem common2 (q g : ℝ) (h : Common q g) : q+0.185*g^2 ≤ 1.33 := by
  obtain ⟨z,k,β,s,t,i,j,hz,hu,rfl,rfl,n,ip,cap,p,c⟩ := h
  have l := Real.sq_sqrt hz
  have r := Real.sq_sqrt (show 0 ≤ 4-3*z by linarith)
  have e := Real.sq_sqrt (show 0 ≤ 1-2*z by linarith)
  rcases le_or_gt z 0.08 with h|h
  · apply weighted _ _ _ _ _ _ _ _ _ _ 1.112 1 n ip cap p c
    · linarith only [h,l,r,sq_nonneg (Real.sqrt z-0.283),sq_nonneg (Real.sqrt (4-3*z)-1.939)]
    · linarith only [hz,e,sq_nonneg (Real.sqrt (1-2*z)-1)]
    all_goals norm_num
  apply weighted _ _ _ _ _ _ _ _ _ _ 1.155 0.917 n ip cap p c (capK _ hz hu)
  · linarith only [h,e,sq_nonneg (Real.sqrt (1-2*z)-0.917)]
  all_goals norm_num

#print axioms weighted
#print axioms common1
#print axioms common2
end Joint91
