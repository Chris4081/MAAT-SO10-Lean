import Upper96.Joint
noncomputable section
namespace MAAT.Fock.Cap
open MAAT.Fermion
set_option maxHeartbeats 4800000

theorem floor287 (X : Four) (j : Axis) (n : N X=1) (hd : diagD X=52/27)
    (hi : 113/81 ≤ wedgeSq X) : 0.1997 < T X j j := by
  have a := scaled X j 1.86 (by norm_num)
  rw [hd] at a
  have b := erased_cap X j
  have c := incident X j
  rw [n] at c
  rw [erase_wedge] at a b
  by_contra! h
  linarith only [a,b,c,h,hi,quad_cap X j,sq_nonneg (T X j j-0.1997)]

theorem window287 {W p M a b c d e f g h i j : ℝ} (input : Constraints W p M a b c d e f g h i j)
    (claim : 113/81 ≤ W) (ll : 0.1997 < j) :
    2.6265 < a+b+c+d ∧ a+b+c+d ≤ 4 ∧
    (1-a)^2+(1-b)^2+(1-c)^2+(1-d)^2 ≤ 0.4811 := by
  obtain ⟨ord,sum,pur,_,_,_,ha,_⟩ := input
  obtain ⟨o1,o2,o3,o4,o5,o6,o7,o8,o9⟩ := ord
  have hh : a < 0.68459 := by
    by_contra! h
    linarith only [h,claim,ha.2,sq_nonneg (a-0.68459)]
  have big : 2.6265 < a+b+c+d := by
    by_contra hm
    have small := le_of_not_gt hm
    have r1 := mul_nonneg (sub_nonneg.mpr o1) (show 0 ≤ (0.68459)-(a) by linarith)
    have r2 := mul_nonneg (sub_nonneg.mpr o2) (show 0 ≤ (0.68459+0.68459)-(a+b) by linarith)
    have r3 := mul_nonneg (sub_nonneg.mpr o3) (show 0 ≤ (0.68459+0.68459+0.68459)-(a+b+c) by linarith)
    have r4 := mul_nonneg (sub_nonneg.mpr o4) (show 0 ≤ (0.68459+0.68459+0.68459+0.57273)-(a+b+c+d) by linarith)
    have r5 := mul_nonneg (sub_nonneg.mpr o5) (show 0 ≤ (0.68459+0.68459+0.68459+0.57273+0.375)-(a+b+c+d+e) by linarith)
    have r6 := mul_nonneg (sub_nonneg.mpr o6) (show 0 ≤ (0.68459+0.68459+0.68459+0.57273+0.375+0.1997)-(a+b+c+d+e+f) by linarith)
    have r7 := mul_nonneg (sub_nonneg.mpr o7) (show 0 ≤ (0.68459+0.68459+0.68459+0.57273+0.375+0.1997+0.1997)-(a+b+c+d+e+f+g) by linarith)
    have r8 := mul_nonneg (sub_nonneg.mpr o8) (show 0 ≤ (0.68459+0.68459+0.68459+0.57273+0.375+0.1997+0.1997+0.1997)-(a+b+c+d+e+f+g+h) by linarith)
    have r9 := mul_nonneg (sub_nonneg.mpr o9) (show 0 ≤ (0.68459+0.68459+0.68459+0.57273+0.375+0.1997+0.1997+0.1997+0.1997)-(a+b+c+d+e+f+g+h+i) by linarith)
    have last := congrArg (fun x : ℝ => j*x) sum
    have dot : a^2+b^2+c^2+d^2+e^2+f^2+g^2+h^2+i^2+j^2 ≤ a*0.68459+b*0.68459+c*0.68459+d*0.57273+e*0.375+f*0.1997+g*0.1997+h*0.1997+i*0.1997+j*0.1997 := by
      linarith only [last,r1,r2,r3,r4,r5,r6,r7,r8,r9]
    linarith only [dot,pur,sq_nonneg (a-0.68459),sq_nonneg (b-0.68459),sq_nonneg (c-0.68459),sq_nonneg (d-0.57273),sq_nonneg (e-0.375),sq_nonneg (f-0.1997),sq_nonneg (g-0.1997),sq_nonneg (h-0.1997),sq_nonneg (i-0.1997),sq_nonneg (j-0.1997)]
  have t : a+b+c+d ≤ 4 := by linarith only [hh,o1,o2,o3]
  refine ⟨big,t,?_⟩
  have hb : b ≤ 0.68459 := by linarith only [hh,o1]
  have hc : c ≤ 0.68459 := by linarith only [hb,o2]
  have r : 0 ≤ (0.68459-a)*(0.68459-b)+(0.68459-a)*(0.68459-c)+(0.68459-a)*(0.68459-d)
       +(0.68459-b)*(0.68459-c)+(0.68459-b)*(0.68459-d)+(0.68459-c)*(0.68459-d) := by
    have k1 := sub_nonneg.mpr hh.le
    have k2 := sub_nonneg.mpr hb
    have k3 := sub_nonneg.mpr hc
    have k4 := sub_nonneg.mpr (o3.trans hc)
    positivity
  have lo : 0 ≤ 1-(a+b+c+d-3*0.68459) := by linarith only [hh,o1,o2,o3]
  have up : 1-(a+b+c+d-3*0.68459) ≤ 1-(2.6265-3*0.68459) := by linarith only [big]
  linarith only [r,pow_le_pow_left₀ lo up 2]


theorem exclude287 {W p M a b c d e f g h i j O Z : ℝ} (input : Constraints W p M a b c d e f g h i j)
    (claim : 113/81 ≤ W) (ll : 0.1997 < j)
    (o : 0 ≤ O) (top : O ≤ 2.5)
    (mix : 12*M ≤ (6-(a+b+c+d)-0.21*O)^2)
    (par : 20*Z ≤ 9*(2-(a+b+c+d)/2+O)^2)
    (covering : 2*(W-M) ≤ Z+((1-a)^2+(1-b)^2+(1-c)^2+(1-d)^2)) : False := by
  obtain ⟨big,t,r⟩ := window287 input claim ll
  obtain ⟨_,_,_,_,union,_,_,_⟩ := input
  have pos : 0 ≤ 6-(a+b+c+d)-0.21*O := by linarith only [t,top]
  have u := pow_le_pow_left₀ pos
    (show 6-(a+b+c+d)-0.21*O ≤ 6-2.6265-0.21*O by linarith only [big]) 2
  by_cases k : O ≤ 0.3
  · have v := pow_le_pow_left₀ (show 0 ≤ 2-(a+b+c+d)/2+O by linarith only [t,o])
      (show 2-(a+b+c+d)/2+O ≤ 2-2.6265/2+O by linarith only [big]) 2
    linarith only [claim,r,covering,mix,par,u,v,o,k,mul_nonneg o (sub_nonneg.mpr k)]
  · have v := pow_le_pow_left₀ pos
      (show 6-(a+b+c+d)-0.21*O ≤ 6-2.6265-0.21*0.3 by linarith only [big,le_of_not_ge k]) 2
    linarith only [v,mix,union,r,claim]

theorem full287 (X : Four) (n : N X=1) (p : p₁ X=7/54) : p₂ X < 287/2916 := by
  obtain ⟨M,t,inp,Y,ny,dd,v9,wy,eq,v0,v1,v2,v3⟩ := data X n p
  by_contra! h
  have claim : 113/81 ≤ wedgeSq X := by linarith only [h,inp.2.2.2.1]
  have low := floor287 Y 5 ny dd (by rwa [wy])
  rw [v9] at low
  have wt := joint_weights Y ny
  have bd := adaptive_upper Y ny
  have zz := pushed_bound Y ny
  rw [Cut.H,v0,v1,v2,v3,eq] at wt
  rw [Cut.H,v0,v1,v2,v3] at zz
  rw [wy,eq,v0,v1,v2,v3] at bd
  obtain ⟨f,g,_,_⟩ := Cut.totals Y
  have oh (i : ℕ) : 0 ≤ Cut.massAt Y i := MAAT.Heavy.nn _
  have o : 0 ≤ Uo Y := by unfold Uo; linarith only [oh 3,oh 1]
  have hi : Uo Y ≤ 2.5 := by unfold Uo; linarith only [ny,f,g,oh 0,oh 2,oh 4,oh 3]
  exact exclude287 inp claim low o hi wt zz bd

theorem bracket287 :
    ∃ m : ℝ, IsGreatest (rangeAt (7/54)) m ∧ 89/972 ≤ m ∧ m < 287/2916 := by
  obtain ⟨m,hm,lo,_⟩ := real_bracket
  refine ⟨m,hm,lo,?_⟩
  obtain ⟨x,⟨n,p⟩,rfl⟩ := hm.1
  exact full287 x n p

end MAAT.Fock.Cap
