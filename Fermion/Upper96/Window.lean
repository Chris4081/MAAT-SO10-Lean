import Upper96.Global
noncomputable section
namespace MAAT.Fock.Cap
open MAAT.Fermion
set_option maxHeartbeats 4800000

theorem floor (X : Four) (j : Axis) (n : N X=1) (hd : diagD X=52/27)
    (hi : 37.75/27 ≤ wedgeSq X) : 0.2025 < T X j j := by
  have a := scaled X j 1.86 (by norm_num)
  rw [hd] at a
  have b := erased_cap X j
  have c := incident X j
  rw [n] at c
  rw [erase_wedge] at a b
  by_contra! h
  linarith only [a,b,c,h,hi,quad_cap X j,sq_nonneg (T X j j-0.2025)]

theorem window {W p M a b c d e f g h i j : ℝ} (input : Constraints W p M a b c d e f g h i j)
    (claim : 37.75/27 ≤ W) (ll : 0.2025 < j) :
    2.6383 < a+b+c+d ∧ a+b+c+d ≤ 4 ∧
    (1-a)^2+(1-b)^2+(1-c)^2+(1-d)^2 ≤ 0.47045 := by
  obtain ⟨ord,sum,pur,_,_,_,ha,_⟩ := input
  obtain ⟨o1,o2,o3,o4,o5,o6,o7,o8,o9⟩ := ord
  have hh : a < 0.68351 := by
    by_contra! h
    linarith only [h,claim,ha.2,sq_nonneg (a-0.68351)]
  have big : 2.6383 < a+b+c+d := by
    by_contra hm
    have small := le_of_not_gt hm
    have r1 := mul_nonneg (sub_nonneg.mpr o1) (show 0 ≤ (0.68351)-(a) by linarith)
    have r2 := mul_nonneg (sub_nonneg.mpr o2) (show 0 ≤ (0.68351+0.68351)-(a+b) by linarith)
    have r3 := mul_nonneg (sub_nonneg.mpr o3) (show 0 ≤ (0.68351+0.68351+0.68351)-(a+b+c) by linarith)
    have r4 := mul_nonneg (sub_nonneg.mpr o4) (show 0 ≤ (0.68351+0.68351+0.68351+0.58777)-(a+b+c+d) by linarith)
    have r5 := mul_nonneg (sub_nonneg.mpr o5) (show 0 ≤ (0.68351+0.68351+0.68351+0.58777+0.3492)-(a+b+c+d+e) by linarith)
    have r6 := mul_nonneg (sub_nonneg.mpr o6) (show 0 ≤ (0.68351+0.68351+0.68351+0.58777+0.3492+0.2025)-(a+b+c+d+e+f) by linarith)
    have r7 := mul_nonneg (sub_nonneg.mpr o7) (show 0 ≤ (0.68351+0.68351+0.68351+0.58777+0.3492+0.2025+0.2025)-(a+b+c+d+e+f+g) by linarith)
    have r8 := mul_nonneg (sub_nonneg.mpr o8) (show 0 ≤ (0.68351+0.68351+0.68351+0.58777+0.3492+0.2025+0.2025+0.2025)-(a+b+c+d+e+f+g+h) by linarith)
    have r9 := mul_nonneg (sub_nonneg.mpr o9) (show 0 ≤ (0.68351+0.68351+0.68351+0.58777+0.3492+0.2025+0.2025+0.2025+0.2025)-(a+b+c+d+e+f+g+h+i) by linarith)
    have last := congrArg (fun x : ℝ => j*x) sum
    have dot : a^2+b^2+c^2+d^2+e^2+f^2+g^2+h^2+i^2+j^2 ≤ a*0.68351+b*0.68351+c*0.68351+d*0.58777+e*0.3492+f*0.2025+g*0.2025+h*0.2025+i*0.2025+j*0.2025 := by
      linarith only [last,r1,r2,r3,r4,r5,r6,r7,r8,r9]
    linarith only [dot,pur,sq_nonneg (a-0.68351),sq_nonneg (b-0.68351),sq_nonneg (c-0.68351),sq_nonneg (d-0.58777),sq_nonneg (e-0.3492),sq_nonneg (f-0.2025),sq_nonneg (g-0.2025),sq_nonneg (h-0.2025),sq_nonneg (i-0.2025),sq_nonneg (j-0.2025)]
  have t : a+b+c+d ≤ 4 := by linarith only [hh,o1,o2,o3]
  refine ⟨big,t,?_⟩
  have hb : b ≤ 0.68351 := by linarith only [hh,o1]
  have hc : c ≤ 0.68351 := by linarith only [hb,o2]
  have r : 0 ≤ (0.68351-a)*(0.68351-b)+(0.68351-a)*(0.68351-c)+(0.68351-a)*(0.68351-d)
       +(0.68351-b)*(0.68351-c)+(0.68351-b)*(0.68351-d)+(0.68351-c)*(0.68351-d) := by
    have k1 := sub_nonneg.mpr hh.le
    have k2 := sub_nonneg.mpr hb
    have k3 := sub_nonneg.mpr hc
    have k4 := sub_nonneg.mpr (o3.trans hc)
    positivity
  have lo : 0 ≤ 1-(a+b+c+d-3*0.68351) := by linarith only [hh,o1,o2,o3]
  have up : 1-(a+b+c+d-3*0.68351) ≤ 1-(2.6383-3*0.68351) := by linarith only [big]
  linarith only [r,pow_le_pow_left₀ lo up 2]

theorem exclude {W p M a b c d e f g h i j O Z : ℝ} (input : Constraints W p M a b c d e f g h i j)
    (claim : 37.75/27 ≤ W) (ll : 0.2025 < j)
    (o : 0 ≤ O) (top : O ≤ 1)
    (mix : 12*M ≤ (6-(a+b+c+d)-0.394*O)^2)
    (par : 5*14*Z ≤ 9*(1+(14-1)*O)^2)
    (covering : 2*(W-M) ≤ Z+((1-a)^2+(1-b)^2+(1-c)^2+(1-d)^2)) : False := by
  obtain ⟨big,t,r⟩ := window input claim ll
  obtain ⟨_,_,_,_,union,m,_,_⟩ := input
  by_cases k : O ≤ 0.065
  · have u := pow_le_pow_left₀ (show 0 ≤ 6-(a+b+c+d) by linarith only [t])
      (show 6-(a+b+c+d) ≤ 6-2.6383 by linarith only [big]) 2
    have v := pow_le_pow_left₀ (show 0 ≤ 1+(14-1)*O by linarith only [o])
      (show 1+(14-1)*O ≤ 1+13*0.065 by linarith only [k]) 2
    linarith only [u,v,m,par,covering,r,claim]
  · have u := pow_le_pow_left₀ (show 0 ≤ 6-(a+b+c+d)-0.394*O by linarith only [t,top])
      (show 6-(a+b+c+d)-0.394*O ≤ 6-2.6383-0.394*0.065 by linarith only [big,le_of_not_ge k]) 2
    linarith only [u,mix,union,r,claim]

end MAAT.Fock.Cap
