import OrbitCheck.Hull
noncomputable section
namespace MAAT.Fock.Cap.AB
open MAAT.Cone MAAT.Heavy MAAT.Fock.Tail MAAT.Fock.Cut MAAT.Fock.Rigidity MAAT.Fermion
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192

theorem data1368 (X : Four) (n : N X=1) (p : p₁ X=7/54) :
    ∃ (M : ℝ) (t : Axis → ℝ), Constraints (wedgeSq X) (p₂ X) M (t 0) (t 1) (t 2)
      (t 3) (t 4) (t 5) (t 6) (t 7) (t 8) (t 9) ∧
    ∃ Y : Four, N Y=1 ∧ diagD Y=52/27 ∧ T Y 5 5=t 9 ∧ wedgeSq Y=wedgeSq X ∧ en (core Y) = M ∧
      T Y 6 6=t 0 ∧ T Y 7 7=t 1 ∧ T Y 8 8=t 2 ∧ T Y 9 9=t 3 ∧ fourTail Y=t 5+t 6+t 7+t 8 := by
  obtain ⟨Y,t,ht,hT,ny,dy,wy,sum,defect⟩ := sorted X
  have val (i : Axis) : T Y i i = t (rotate i) := by
    change TM Y i i = _
    rw [hT,Matrix.diagonal_apply_eq];rfl
  have dn : D X=52/27 := by rw [(identities X n).1,p]; norm_num
  have dd : diagD Y=52/27 := (diag_natural hT).trans (dy.trans dn)
  have yn := ny.trans n
  have v0 : T Y 6 6=t 0 := val 6
  have v1 : T Y 7 7=t 1 := val 7
  have v2 : T Y 8 8=t 2 := val 8
  have v3 : T Y 9 9=t 3 := val 9
  have v9 : T Y 5 5=t 9 := val 5
  have a := axis_data Y 6 yn dd
  have b := axis_data Y 5 yn dd
  rw [v0,wy] at a
  rw [v9,wy] at b
  have m := sector Y yn
  have u := union_bound Y yn
  rw [Cut.H,v0,v1,v2,v3] at m
  rw [v0,v1,v2,v3,wy] at u
  rw [n] at sum defect
  have enum (f : Axis → ℝ) : ∑ i, f i = f 0+f 1+f 2+f 3+f 4+f 5+f 6+f 7+f 8+f 9 := by
    simp only [Axis,Fin.sum_univ_succ,add_assoc,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    rfl
  rw [enum] at sum defect
  norm_num at sum defect
  refine ⟨en (core Y),t,?_,Y,yn,dd,v9,wy,rfl,v0,v1,v2,v3,?_⟩
  refine ⟨⟨ht (by decide),ht (by decide),ht (by decide),ht (by decide),ht (by decide),
    ht (by decide),ht (by decide),ht (by decide),ht (by decide)⟩,?_,?_,?_,u,m,a,b⟩
  · linarith only [sum]
  · linarith only [sum,defect,dn]
  · rw [(identities X n).2,p]

  · have v5 : T Y 1 1=t 5 := val 1
    have v6 : T Y 2 2=t 6 := val 2
    have v7 : T Y 3 3=t 7 := val 3
    have v8 : T Y 4 4=t 8 := val 4
    rw [fourTail,v5,v6,v7,v8]

lemma curve1368 {W M L P Z : ℝ} (l : 2.523 ≤ L) (t : L ≤ 2.776)
    (r : P ≤ 0.594) (union : W-M ≤ P)
    (core : 12*M ≤ (6-L)^2) (cover : 2*(W-M) ≤ Z+P)
    (wt : 0 < M → 0 < Z → Real.sqrt M+0.22*Real.sqrt Z ≤ 2.06782-0.3926825*L)
    (wm : 0 < M → 0 < Z → Real.sqrt M+0.30*Real.sqrt Z ≤ 2.23563-0.4416449*L)
    (wh : 0 < M → 0 < Z → Real.sqrt M+0.39*Real.sqrt Z ≤ 2.42164-0.4941892*L) :
    W < 1.368 := by
  by_contra! h
  have pm : 0 < M := by linarith only [t,r,h,union]
  have loss := mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr t)
  have f : 0.35^2 < Z := by linarith only [l,loss,core,cover,h,r]
  have pz : 0 < Z := by linarith only [f]
  let z := Real.sqrt Z
  have hz : 0 ≤ z := Real.sqrt_nonneg _
  have zz : z^2=Z := Real.sq_sqrt pz.le
  have cap (u : ℝ) (b : Real.sqrt M ≤ u) : M ≤ u^2 := by
    simpa only [Real.sq_sqrt pm.le] using pow_le_pow_left₀ (Real.sqrt_nonneg M) b 2
  have left : 0.35 < z := by
    by_contra! a
    linarith only [zz,f,pow_le_pow_left₀ hz a 2]
  by_cases k : z ≤ 0.565
  · have u := cap (2.06782-0.3926825*L-0.22*z) (by unfold z;linarith only [wt pm pz])
    have q := mul_nonneg (sub_nonneg.mpr left.le) (sub_nonneg.mpr k)
    have v := mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr k)
    linarith only [u,q,v,l,loss,k,zz,h,r,cover]
  by_cases i : z ≤ 0.614
  · have u := cap (2.23563-0.4416449*L-0.30*z) (by unfold z;linarith only [wm pm pz])
    have q := mul_nonneg (sub_nonneg.mpr (le_of_not_ge k)) (sub_nonneg.mpr i)
    have v := mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr i)
    linarith only [u,q,v,l,loss,i,le_of_not_ge k,zz,h,r,cover]
  by_cases j : z ≤ 0.771
  · have u := cap (2.42164-0.4941892*L-0.39*z) (by unfold z;linarith only [wh pm pz])
    have q := mul_nonneg (sub_nonneg.mpr (le_of_not_ge i)) (sub_nonneg.mpr j)
    have v := mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr j)
    linarith only [u,q,v,l,loss,j,le_of_not_ge i,zz,h,r,cover]
  · have q : 0.771 ≤ Real.sqrt Z := le_of_not_ge j
    have u := cap (2.42164-0.4941892*L-0.39*0.771) (by linarith only [wh pm pz,q])
    linarith only [u,l,loss,h,r,union]

theorem full1368 (X : Four) (n : N X=1) (p : p₁ X=7/54) : p₂ X < 11867/121500 := by
  obtain ⟨M,t,inp,Y,ny,dd,v9,wy,eq,v0,v1,v2,v3,ft⟩ := data1368 X n p
  by_contra! h
  have claim : 1.368 ≤ wedgeSq X := by linarith only [h,inp.2.2.2.1]
  have low := floor1368 Y 5 ny dd (by rwa [wy])
  rw [v9] at low
  have bot : 0.963 ≤ fourTail Y+T Y 5 5 := by
    apply bottom_five Y ny dd (by rwa [wy])
    rw [v9,ft]
    obtain ⟨_,_,_,_,_,o6,o7,o8,o9⟩ := inp.1
    linarith only [o6,o7,o8,o9]
  rw [v9,ft] at bot
  obtain ⟨l,u,r⟩ := hull1368 inp claim low bot
  obtain ⟨_,_,_,_,union,m,_,_⟩ := inp
  have bd := adaptive_upper Y ny
  rw [wy,eq,v0,v1,v2,v3] at bd
  apply (not_lt.mpr claim)
  apply curve1368 l u r union m bd
  · intro j z
    have q := weighted_low4 Y ny (by rwa [eq]) z
    rwa [Cut.H,v0,v1,v2,v3,eq] at q
  · intro j z
    have q := weighted_mid4 Y ny (by rwa [eq]) z
    rwa [Cut.H,v0,v1,v2,v3,eq] at q
  · intro j z
    have q := weighted_high4 Y ny (by rwa [eq]) z
    rwa [Cut.H,v0,v1,v2,v3,eq] at q

theorem bracket1368 :
    ∃ m : ℝ, IsGreatest (rangeAt (7/54)) m ∧ 89/972 ≤ m ∧ m < 11867/121500 := by
  obtain ⟨m,hm,lo,_⟩ := real_bracket
  refine ⟨m,hm,lo,?_⟩
  obtain ⟨x,⟨n,p⟩,rfl⟩ := hm.1
  exact full1368 x n p


end MAAT.Fock.Cap.AB

#print axioms MAAT.Fock.Cap.AB.full1368
#print axioms MAAT.Fock.Cap.AB.bracket1368
