import FourthCheck.Lines
import Fourth
noncomputable section
namespace MAAT.Fock.Cap.AB
open MAAT.Cone MAAT.Heavy MAAT.Fock.Tail MAAT.Fock.Cut MAAT.Fock.Rigidity MAAT.Fermion
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
lemma curve4 {W M L P Z : ℝ} (l : 2.49 ≤ L) (t : L ≤ 2.76)
    (r : P ≤ 0.5701+0.48*(L-2.49)) (union : W-M ≤ P)
    (core : 12*M ≤ (6-L)^2) (cover : 2*(W-M) ≤ Z+P)
    (wt : 0 < M → 0 < Z → Real.sqrt M+0.22*Real.sqrt Z ≤ 2.06782-0.3926825*L)
    (wm : 0 < M → 0 < Z → Real.sqrt M+0.30*Real.sqrt Z ≤ 2.23563-0.4416449*L)
    (wh : 0 < M → 0 < Z → Real.sqrt M+0.39*Real.sqrt Z ≤ 2.42164-0.4941892*L) :
    W < 1.38 := by
  by_contra! h
  have pm : 0 < M := by linarith only [t,r,h,union]
  have loss := mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr t)
  have f : 0.36^2 < Z := by linarith only [l,loss,core,cover,h,r]
  have pz : 0 < Z := by linarith only [f]
  let z := Real.sqrt Z
  have hz : 0 ≤ z := Real.sqrt_nonneg _
  have zz : z^2=Z := Real.sq_sqrt pz.le
  have cap (u : ℝ) (b : Real.sqrt M ≤ u) : M ≤ u^2 := by
    simpa only [Real.sq_sqrt pm.le] using pow_le_pow_left₀ (Real.sqrt_nonneg M) b 2
  have left : 0.36 < z := by
    by_contra! a
    linarith only [zz,f,pow_le_pow_left₀ hz a 2]
  by_cases k : z ≤ 0.565
  · have u := cap (2.06782-0.3926825*L-0.22*z) (by unfold z;linarith only [wt pm pz])
    have q := mul_nonneg (sub_nonneg.mpr left.le) (sub_nonneg.mpr k)
    have v := mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr k)
    linarith only [u,q,v,l,loss,k,zz,h,r,cover]
  by_cases i : z ≤ 0.618
  · have u := cap (2.23563-0.4416449*L-0.30*z) (by unfold z;linarith only [wm pm pz])
    have q := mul_nonneg (sub_nonneg.mpr (le_of_not_ge k)) (sub_nonneg.mpr i)
    have v := mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr i)
    linarith only [u,q,v,l,loss,i,le_of_not_ge k,zz,h,r,cover]
  by_cases j : z ≤ 0.755
  · have u := cap (2.42164-0.4941892*L-0.39*z) (by unfold z;linarith only [wh pm pz])
    have q := mul_nonneg (sub_nonneg.mpr (le_of_not_ge i)) (sub_nonneg.mpr j)
    have v := mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr j)
    linarith only [u,q,v,l,loss,j,le_of_not_ge i,zz,h,r,cover]
  · have q : 0.755 ≤ Real.sqrt Z := le_of_not_ge j
    have u := cap (2.42164-0.4941892*L-0.39*0.755) (by linarith only [wh pm pz,q])
    linarith only [u,l,loss,h,r,union]

theorem full4 (X : Four) (n : N X=1) (p : p₁ X=7/54) : p₂ X < 4763/48600 := by
  obtain ⟨M,t,inp,Y,ny,dd,v9,wy,eq,v0,v1,v2,v3⟩ := data X n p
  by_contra! h
  have claim : 1.38 ≤ wedgeSq X := by linarith only [h,inp.2.2.2.1]
  have low := floor4 Y 5 ny dd (by rwa [wy])
  rw [v9] at low
  obtain ⟨l,u,r⟩ := hull4 inp claim low
  obtain ⟨_,_,_,_,union,m,_,_⟩ := inp
  have bd := adaptive_upper Y ny
  rw [wy,eq,v0,v1,v2,v3] at bd
  apply (not_lt.mpr claim)
  apply curve4 l u r union m bd
  · intro j z
    have q := weighted_low4 Y ny (by rwa [eq]) z
    rwa [Cut.H,v0,v1,v2,v3,eq] at q
  · intro j z
    have q := weighted_mid4 Y ny (by rwa [eq]) z
    rwa [Cut.H,v0,v1,v2,v3,eq] at q
  · intro j z
    have q := weighted_high4 Y ny (by rwa [eq]) z
    rwa [Cut.H,v0,v1,v2,v3,eq] at q

theorem bracket4 :
    ∃ m : ℝ, IsGreatest (rangeAt (7/54)) m ∧ 89/972 ≤ m ∧ m < 4763/48600 := by
  obtain ⟨m,hm,lo,_⟩ := real_bracket
  refine ⟨m,hm,lo,?_⟩
  obtain ⟨x,⟨n,p⟩,rfl⟩ := hm.1
  exact full4 x n p


end MAAT.Fock.Cap.AB
