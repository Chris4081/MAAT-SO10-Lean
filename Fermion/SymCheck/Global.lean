import SymCheck.Lower
import SymCheck.Hull
noncomputable section
namespace MAAT.Fock.Cap.AB
open MAAT.Cone MAAT.Heavy MAAT.Fock.Tail MAAT.Fock.Cut MAAT.Fock.Rigidity MAAT.Fermion
set_option maxHeartbeats 21500000
set_option maxRecDepth 8192

lemma curve13592 {W M L P Z : ℝ} (l : 2.5271 ≤ L) (t : L ≤ 2.78768)
    (r : P ≤ 0.5933) (union : W-M ≤ P)
    (core : 12*M ≤ (6-L)^2) (cover : 2*(W-M) ≤ Z+P)
    (wt : 0 < M → 0 < Z → Real.sqrt M+0.22*Real.sqrt Z ≤ 2.06782-0.3926825*L)
    (wm : 0 < M → 0 < Z → Real.sqrt M+0.30*Real.sqrt Z ≤ 2.23563-0.4416449*L)
    (wh : 0 < M → 0 < Z → Real.sqrt M+0.39*Real.sqrt Z ≤ 2.42164-0.4941892*L) :
    W < 1.3592 := by
  by_contra! h
  have pm : 0 < M := by linarith only [t,r,h,union]
  have loss := mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr t)
  have f : 0.33^2 < Z := by linarith only [l,loss,core,cover,h,r]
  have pz : 0 < Z := by linarith only [f]
  let z := Real.sqrt Z
  have hz : 0 ≤ z := Real.sqrt_nonneg _
  have zz : z^2=Z := Real.sq_sqrt pz.le
  have cap (u : ℝ) (b : Real.sqrt M ≤ u) : M ≤ u^2 := by
    simpa only [Real.sq_sqrt pm.le] using pow_le_pow_left₀ (Real.sqrt_nonneg M) b 2
  have left : 0.33 < z := by
    by_contra! a
    linarith only [zz,f,pow_le_pow_left₀ hz a 2]
  by_cases k : z ≤ 0.551
  · have u := cap (2.06782-0.3926825*L-0.22*z) (by unfold z;linarith only [wt pm pz])
    have q := mul_nonneg (sub_nonneg.mpr left.le) (sub_nonneg.mpr k)
    have v := mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr k)
    linarith only [u,q,v,l,loss,k,zz,h,r,cover]
  by_cases i : z ≤ 0.5914
  · have u := cap (2.23563-0.4416449*L-0.30*z) (by unfold z;linarith only [wm pm pz])
    have q := mul_nonneg (sub_nonneg.mpr (le_of_not_ge k)) (sub_nonneg.mpr i)
    have v := mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr i)
    linarith only [u,q,v,l,loss,i,le_of_not_ge k,zz,h,r,cover]
  by_cases j : z ≤ 0.7703
  · have u := cap (2.42164-0.4941892*L-0.39*z) (by unfold z;linarith only [wh pm pz])
    have q := mul_nonneg (sub_nonneg.mpr (le_of_not_ge i)) (sub_nonneg.mpr j)
    have v := mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr j)
    linarith only [u,q,v,l,loss,j,le_of_not_ge i,zz,h,r,cover]
  · have q : 0.7703 ≤ Real.sqrt Z := le_of_not_ge j
    have u := cap (2.42164-0.4941892*L-0.39*0.7703) (by linarith only [wh pm pz,q])
    linarith only [u,l,loss,h,r,union]

lemma curveSmall {W M L P Z : ℝ} (l : 2.5248 ≤ L) (t : L ≤ 2.78768)
    (r : P ≤ 0.5888) (union : W-M ≤ P)
    (core : 12*M ≤ (6-L)^2) (cover : 2*(W-M) ≤ Z+P)
    (wt : 0 < M → 0 < Z → Real.sqrt M+0.22*Real.sqrt Z ≤ 2.06782-0.3926825*L)
    (wm : 0 < M → 0 < Z → Real.sqrt M+0.30*Real.sqrt Z ≤ 2.23563-0.4416449*L)
    (wh : 0 < M → 0 < Z → Real.sqrt M+0.39*Real.sqrt Z ≤ 2.42164-0.4941892*L) :
    W < 1.3592 := by
  by_contra! h
  have pm : 0 < M := by linarith only [t,r,h,union]
  have loss := mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr t)
  have f : 0.33^2 < Z := by linarith only [l,loss,core,cover,h,r]
  have pz : 0 < Z := by linarith only [f]
  let z := Real.sqrt Z
  have hz : 0 ≤ z := Real.sqrt_nonneg _
  have zz : z^2=Z := Real.sq_sqrt pz.le
  have cap (u : ℝ) (b : Real.sqrt M ≤ u) : M ≤ u^2 := by
    simpa only [Real.sq_sqrt pm.le] using pow_le_pow_left₀ (Real.sqrt_nonneg M) b 2
  have left : 0.33 < z := by
    by_contra! a
    linarith only [zz,f,pow_le_pow_left₀ hz a 2]
  by_cases k : z ≤ 0.551
  · have u := cap (2.06782-0.3926825*L-0.22*z) (by unfold z;linarith only [wt pm pz])
    have q := mul_nonneg (sub_nonneg.mpr left.le) (sub_nonneg.mpr k)
    have v := mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr k)
    linarith only [u,q,v,l,loss,k,zz,h,r,cover]
  by_cases i : z ≤ 0.5914
  · have u := cap (2.23563-0.4416449*L-0.30*z) (by unfold z;linarith only [wm pm pz])
    have q := mul_nonneg (sub_nonneg.mpr (le_of_not_ge k)) (sub_nonneg.mpr i)
    have v := mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr i)
    linarith only [u,q,v,l,loss,i,le_of_not_ge k,zz,h,r,cover]
  by_cases j : z ≤ 0.7703
  · have u := cap (2.42164-0.4941892*L-0.39*z) (by unfold z;linarith only [wh pm pz])
    have q := mul_nonneg (sub_nonneg.mpr (le_of_not_ge i)) (sub_nonneg.mpr j)
    have v := mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr j)
    linarith only [u,q,v,l,loss,j,le_of_not_ge i,zz,h,r,cover]
  · have q : 0.7703 ≤ Real.sqrt Z := le_of_not_ge j
    have u := cap (2.42164-0.4941892*L-0.39*0.7703) (by linarith only [wh pm pz,q])
    linarith only [u,l,loss,h,r,union]

theorem full13592 (X : Four) (n : N X=1) (p : p₁ X=7/54) : p₂ X < 118373/1215000 := by
  obtain ⟨M,t,inp,Y,ny,dd,v9,wy,eq,v0,v1,v2,v3,ft,variance⟩ := data13595 X n p
  by_contra! h
  have claim : 1.3592 ≤ wedgeSq X := by linarith only [h,inp.2.2.2.1]
  have low := floor13592 Y 5 ny dd (by rwa [wy])
  rw [v9] at low
  have bot : 1.24768 ≤ q5 Y+1.5*T Y 5 5 := by
    apply floor_pair _ _ (by linarith only [low,v9])
    · rw [v9,ft]
      obtain ⟨_,_,_,_,_,o6,o7,o8,o9⟩ := inp.1
      linarith only [o6,o7,o8,o9]
    · have r := one_tail Y ny dd 5 (by decide)
      linarith only [r,claim,wy,sq_nonneg (q5 (erased Y 5)-MaatisTail.center (q5 Y+1.5*T Y 5 5) (T Y 5 5))]
  have strong := variance_tail Y ny dd 5 (by decide)
  have bound : 1.3592+(60/59)*v4 Y 5 ≤ MaatisTail.g (q5 Y+1.5*T Y 5 5) (T Y 5 5) :=
    by linarith only [strong,claim,wy,sq_nonneg (rest5 Y 5)]
  have qmin : 0.95975 ≤ q5 Y := by
    have h : 5*T Y 5 5 ≤ q5 Y := by
      rw [v9,ft]
      obtain ⟨_,_,_,_,_,o6,o7,o8,o9⟩ := inp.1
      linarith only [o6,o7,o8,o9]
    linarith only [h,bot]
  rw [v9,ft] at bot
  rw [ft] at qmin
  rw [variance,v9,ft] at bound
  obtain ⟨u,cases⟩ := hull13592 inp claim low bot qmin bound
  obtain ⟨_,_,_,_,union,m,_,_⟩ := inp
  have bd := adaptive_upper Y ny
  rw [wy,eq,v0,v1,v2,v3] at bd
  apply (not_lt.mpr claim)
  rcases cases with ⟨l,r⟩|⟨l,r⟩
  · apply curve13592 l u r union m bd
    · intro j z
      have q := weighted_low4 Y ny (by rwa [eq]) z
      rwa [Cut.H,v0,v1,v2,v3,eq] at q
    · intro j z
      have q := weighted_mid4 Y ny (by rwa [eq]) z
      rwa [Cut.H,v0,v1,v2,v3,eq] at q
    · intro j z
      have q := weighted_high4 Y ny (by rwa [eq]) z
      rwa [Cut.H,v0,v1,v2,v3,eq] at q
  apply curveSmall l u r union m bd
  · intro j z
    have q := weighted_low4 Y ny (by rwa [eq]) z
    rwa [Cut.H,v0,v1,v2,v3,eq] at q
  · intro j z
    have q := weighted_mid4 Y ny (by rwa [eq]) z
    rwa [Cut.H,v0,v1,v2,v3,eq] at q
  · intro j z
    have q := weighted_high4 Y ny (by rwa [eq]) z
    rwa [Cut.H,v0,v1,v2,v3,eq] at q

theorem bracket13592 :
    ∃ m : ℝ, IsGreatest (rangeAt (7/54)) m ∧ 89/972 ≤ m ∧ m < 118373/1215000 := by
  obtain ⟨m,hm,lo,_⟩ := real_bracket
  refine ⟨m,hm,lo,?_⟩
  obtain ⟨x,⟨n,p⟩,rfl⟩ := hm.1
  exact full13592 x n p


end MAAT.Fock.Cap.AB

#print axioms MAAT.Fock.Cap.AB.full13592
#print axioms MAAT.Fock.Cap.AB.bracket13592
