import Coupled.Weight
noncomputable section
namespace MAAT.Fock.Cap.AB
open MAAT.Fermion
set_option maxHeartbeats 4800000

theorem floor191 (X : Four) (j : Axis) (n : N X=1) (hd : diagD X=52/27)
    (hi : 25/18 ≤ wedgeSq X) : 0.19406 < T X j j := by
  have a := scaled X j 1.86 (by norm_num)
  rw [hd] at a
  have b := erased_cap X j
  have c := incident X j
  rw [n] at c
  rw [erase_wedge] at a b
  by_contra! h
  linarith only [a,b,c,h,hi,quad_cap X j,sq_nonneg (T X j j-0.19406)]

theorem window191 {W p M a b c d e f g h i j : ℝ} (input : Constraints W p M a b c d e f g h i j)
    (claim : 25/18 ≤ W) (ll : 0.19406 < j) :
    2.565 < a+b+c+d ∧ a+b+c+d ≤ 4 ∧
    (1-a)^2+(1-b)^2+(1-c)^2+(1-d)^2 ≤ 0.54 := by
  obtain ⟨ord,sum,pur,_,_,_,ha,_⟩ := input
  obtain ⟨o1,o2,o3,o4,o5,o6,o7,o8,o9⟩ := ord
  have hh : a < 0.68675 := by
    by_contra! h
    linarith only [h,claim,ha.2,sq_nonneg (a-0.68675)]
  have big : 2.565 < a+b+c+d := by
    by_contra hm
    have small := le_of_not_gt hm
    have r1 := mul_nonneg (sub_nonneg.mpr o1) (show 0 ≤ (0.68675)-(a) by linarith)
    have r2 := mul_nonneg (sub_nonneg.mpr o2) (show 0 ≤ (0.68675+0.68675)-(a+b) by linarith)
    have r3 := mul_nonneg (sub_nonneg.mpr o3) (show 0 ≤ (0.68675+0.68675+0.68675)-(a+b+c) by linarith)
    have r4 := mul_nonneg (sub_nonneg.mpr o4) (show 0 ≤ (0.68675+0.68675+0.68675+0.50475)-(a+b+c+d) by linarith)
    have r5 := mul_nonneg (sub_nonneg.mpr o5) (show 0 ≤ (0.68675+0.68675+0.68675+0.50475+0.4647)-(a+b+c+d+e) by linarith)
    have r6 := mul_nonneg (sub_nonneg.mpr o6) (show 0 ≤ (0.68675+0.68675+0.68675+0.50475+0.4647+0.19406)-(a+b+c+d+e+f) by linarith)
    have r7 := mul_nonneg (sub_nonneg.mpr o7) (show 0 ≤ (0.68675+0.68675+0.68675+0.50475+0.4647+0.19406+0.19406)-(a+b+c+d+e+f+g) by linarith)
    have r8 := mul_nonneg (sub_nonneg.mpr o8) (show 0 ≤ (0.68675+0.68675+0.68675+0.50475+0.4647+0.19406+0.19406+0.19406)-(a+b+c+d+e+f+g+h) by linarith)
    have r9 := mul_nonneg (sub_nonneg.mpr o9) (show 0 ≤ (0.68675+0.68675+0.68675+0.50475+0.4647+0.19406+0.19406+0.19406+0.19406)-(a+b+c+d+e+f+g+h+i) by linarith)
    have last := congrArg (fun x : ℝ => j*x) sum
    have dot : a^2+b^2+c^2+d^2+e^2+f^2+g^2+h^2+i^2+j^2 ≤ a*0.68675+b*0.68675+c*0.68675+d*0.50475+e*0.4647+f*0.19406+g*0.19406+h*0.19406+i*0.19406+j*0.19406 := by
      linarith only [last,r1,r2,r3,r4,r5,r6,r7,r8,r9]
    linarith only [dot,pur,sq_nonneg (a-0.68675),sq_nonneg (b-0.68675),sq_nonneg (c-0.68675),sq_nonneg (d-0.50475),sq_nonneg (e-0.4647),sq_nonneg (f-0.19406),sq_nonneg (g-0.19406),sq_nonneg (h-0.19406),sq_nonneg (i-0.19406),sq_nonneg (j-0.19406)]
  have t : a+b+c+d ≤ 4 := by linarith only [hh,o1,o2,o3]
  refine ⟨big,t,?_⟩
  have hb : b ≤ 0.68675 := by linarith only [hh,o1]
  have hc : c ≤ 0.68675 := by linarith only [hb,o2]
  have r : 0 ≤ (0.68675-a)*(0.68675-b)+(0.68675-a)*(0.68675-c)+(0.68675-a)*(0.68675-d)
       +(0.68675-b)*(0.68675-c)+(0.68675-b)*(0.68675-d)+(0.68675-c)*(0.68675-d) := by
    have k1 := sub_nonneg.mpr hh.le
    have k2 := sub_nonneg.mpr hb
    have k3 := sub_nonneg.mpr hc
    have k4 := sub_nonneg.mpr (o3.trans hc)
    positivity
  have lo : 0 ≤ 1-(a+b+c+d-3*0.68675) := by linarith only [hh,o1,o2,o3]
  have up : 1-(a+b+c+d-3*0.68675) ≤ 1-(2.565-3*0.68675) := by linarith only [big]
  linarith only [r,pow_le_pow_left₀ lo up 2]


theorem contradict191 {W p M a b c d e f g h i j Z : ℝ} (input : Constraints W p M a b c d e f g h i j)
    (claim : 25/18 ≤ W) (ll : 0.19406 < j)
    (cover : 2*(W-M) ≤ Z+((1-a)^2+(1-b)^2+(1-c)^2+(1-d)^2))
    (wt : 0 < M → 0 < Z → Real.sqrt M+0.18*Real.sqrt Z ≤ 2.007-0.3745*(a+b+c+d)) :
    False := by
  obtain ⟨big,t,r⟩ := window191 input claim ll
  obtain ⟨_,_,_,_,union,m,_,_⟩ := input
  have pm : 0 < M := by linarith only [claim,union,r]
  have pz : 0 < Z := by
    have low := pow_le_pow_left₀ (show 0 ≤ 6-(a+b+c+d) by linarith only [t])
      (show 6-(a+b+c+d) ≤ 6-2.565 by linarith only [big]) 2
    linarith only [low,m,claim,cover,r]
  let z := Real.sqrt Z
  have hz : 0 ≤ z := Real.sqrt_nonneg _
  have zz : z^2=Z := Real.sq_sqrt pz.le
  have h1 : Real.sqrt M ≤ 1.047-0.18*z := by unfold z;linarith only [big,wt pm pz]
  have upper := pow_le_pow_left₀ (Real.sqrt_nonneg M) h1 2
  rw [Real.sq_sqrt pm.le] at upper
  by_cases k : z ≤ 0.735
  · linarith only [upper,zz,r,claim,cover,k,mul_nonneg hz (sub_nonneg.mpr k)]
  · have a1 : Real.sqrt M ≤ 1.047-0.18*0.735 := by linarith only [h1,le_of_not_ge k]
    have a2 := pow_le_pow_left₀ (Real.sqrt_nonneg M) a1 2
    rw [Real.sq_sqrt pm.le] at a2
    linarith only [a2,r,claim,union]

theorem full191 (X : Four) (n : N X=1) (p : p₁ X=7/54) : p₂ X < 191/1944 := by
  obtain ⟨M,t,inp,Y,ny,dd,v9,wy,eq,v0,v1,v2,v3⟩ := data X n p
  by_contra! h
  have claim : 25/18 ≤ wedgeSq X := by linarith only [h,inp.2.2.2.1]
  have low := floor191 Y 5 ny dd (by rwa [wy])
  rw [v9] at low
  have bd := adaptive_upper Y ny
  rw [wy,eq,v0,v1,v2,v3] at bd
  apply contradict191 inp claim low bd
  intro m z
  have q := weighted_line Y ny (by rwa [eq]) z
  rwa [Cut.H,v0,v1,v2,v3,eq] at q

theorem bracket191 :
    ∃ m : ℝ, IsGreatest (rangeAt (7/54)) m ∧ 89/972 ≤ m ∧ m < 191/1944 := by
  obtain ⟨m,hm,lo,_⟩ := real_bracket
  refine ⟨m,hm,lo,?_⟩
  obtain ⟨x,⟨n,p⟩,rfl⟩ := hm.1
  exact full191 x n p

end MAAT.Fock.Cap.AB
