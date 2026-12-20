import OrbitCheck.Covariance
noncomputable section
namespace MAAT.Fock.Cap.AB
open MAAT.Cone MAAT.Heavy MAAT.Fock.Tail MAAT.Fock.Cut MAAT.Fock.Rigidity MAAT.Fermion
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
lemma hull_new {W p M a b c d e f g h i j : ℝ} (input : Constraints W p M a b c d e f g h i j)
    (claim : 1.376 ≤ W) (ll : 0.1881 ≤ j) :
    2.4948 ≤ a+b+c+d ∧ a+b+c+d ≤ 2.7664 ∧
    (1-a)^2+(1-b)^2+(1-c)^2+(1-d)^2 ≤ 0.5665+0.625*(a+b+c+d-2.4948) := by
  obtain ⟨ord,sum,pur,_,_,_,ha,_⟩ := input
  obtain ⟨o1,o2,o3,o4,o5,o6,o7,o8,o9⟩ := ord
  have hh : a ≤ 0.6916 := by
    by_contra! h
    linarith only [h,claim,ha.2,sq_nonneg (a-0.6916)]
  let L := a+b+c+d
  have up : a^2+b^2+c^2+d^2 ≤ (0.6916+d)*L-4*0.6916*d := by
    unfold L
    have est (x : ℝ) (r : d ≤ x) (t : x ≤ 0.6916) := mul_nonneg (sub_nonneg.mpr r) (sub_nonneg.mpr t)
    linarith only [est a (by linarith) hh,est b (by linarith) (by linarith),
      est c o3 (by linarith)]
  have lo : e^2+f^2+g^2+h^2+i^2+j^2 ≤ (d+0.1881)*(4-L)-6*(0.1881)*d := by
    have s : 4-L=e+f+g+h+i+j := by unfold L;linarith only [sum]
    rw [s]
    have est (x : ℝ) (r : 0.1881 ≤ x) (t : x ≤ d) := mul_nonneg (sub_nonneg.mpr r) (sub_nonneg.mpr t)
    linarith only [est e (by linarith) o4,est f (by linarith) (by linarith),
      est g (by linarith) (by linarith),est h (by linarith) (by linarith),
      est i (by linarith) (by linarith),est j ll (by linarith)]
  have dl : 4*d ≤ L := by unfold L;linarith only [o1,o2,o3]
  have low : 2.4948 ≤ L := by linarith only [up,lo,pur,dl]
  have ld : 0.6237-4.8*(L-2.4948) ≤ d := by linarith only [up,lo,pur,low]
  have top : L ≤ 2.7664 := by unfold L;linarith only [o1,o2,o3,hh]
  refine ⟨low,show L ≤ _ from by linarith only [top],?_⟩
  have k := mul_nonneg (sub_nonneg.mpr ld) (sub_nonneg.mpr top)
  have ex : (1-a)^2+(1-b)^2+(1-c)^2+(1-d)^2 =
       4-2*L+(a^2+b^2+c^2+d^2) := by unfold L;ring
  change _ ≤ 0.5665+0.625*(L-2.4948)
  linarith only [k,ex,up,sq_nonneg (L-2.4948),low]


lemma curve_new {W M L P Z : ℝ} (l : 2.4948 ≤ L) (t : L ≤ 2.7664)
    (r : P ≤ 0.5665+0.625*(L-2.4948)) (union : W-M ≤ P)
    (core : 12*M ≤ (6-L)^2) (cover : 2*(W-M) ≤ Z+P)
    (wt : 0 < M → 0 < Z → Real.sqrt M+0.22*Real.sqrt Z ≤ 2.06782-0.3926825*L)
    (wm : 0 < M → 0 < Z → Real.sqrt M+0.30*Real.sqrt Z ≤ 2.23563-0.4416449*L)
    (wh : 0 < M → 0 < Z → Real.sqrt M+0.39*Real.sqrt Z ≤ 2.42164-0.4941892*L) :
    W < 1.376 := by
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
  by_cases i : z ≤ 0.614
  · have u := cap (2.23563-0.4416449*L-0.30*z) (by unfold z;linarith only [wm pm pz])
    have q := mul_nonneg (sub_nonneg.mpr (le_of_not_ge k)) (sub_nonneg.mpr i)
    have v := mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr i)
    linarith only [u,q,v,l,loss,i,le_of_not_ge k,zz,h,r,cover]
  by_cases j : z ≤ 0.753
  · have u := cap (2.42164-0.4941892*L-0.39*z) (by unfold z;linarith only [wh pm pz])
    have q := mul_nonneg (sub_nonneg.mpr (le_of_not_ge i)) (sub_nonneg.mpr j)
    have v := mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr j)
    linarith only [u,q,v,l,loss,j,le_of_not_ge i,zz,h,r,cover]
  · have q : 0.753 ≤ Real.sqrt Z := le_of_not_ge j
    have u := cap (2.42164-0.4941892*L-0.39*0.753) (by linarith only [wh pm pz,q])
    linarith only [u,l,loss,h,r,union]

theorem full_new (X : Four) (n : N X=1) (p : p₁ X=7/54) : p₂ X < 5947/60750 := by
  obtain ⟨M,t,inp,Y,ny,dd,v9,wy,eq,v0,v1,v2,v3⟩ := data X n p
  by_contra! h
  have claim : 1.376 ≤ wedgeSq X := by linarith only [h,inp.2.2.2.1]
  have low := floor_new Y 5 ny dd (by rwa [wy])
  rw [v9] at low
  obtain ⟨l,u,r⟩ := hull_new inp claim low
  obtain ⟨_,_,_,_,union,m,_,_⟩ := inp
  have bd := adaptive_upper Y ny
  rw [wy,eq,v0,v1,v2,v3] at bd
  apply (not_lt.mpr claim)
  apply curve_new l u r union m bd
  · intro j z
    have q := weighted_low4 Y ny (by rwa [eq]) z
    rwa [Cut.H,v0,v1,v2,v3,eq] at q
  · intro j z
    have q := weighted_mid4 Y ny (by rwa [eq]) z
    rwa [Cut.H,v0,v1,v2,v3,eq] at q
  · intro j z
    have q := weighted_high4 Y ny (by rwa [eq]) z
    rwa [Cut.H,v0,v1,v2,v3,eq] at q

theorem bracket_new :
    ∃ m : ℝ, IsGreatest (rangeAt (7/54)) m ∧ 89/972 ≤ m ∧ m < 5947/60750 := by
  obtain ⟨m,hm,lo,_⟩ := real_bracket
  refine ⟨m,hm,lo,?_⟩
  obtain ⟨x,⟨n,p⟩,rfl⟩ := hm.1
  exact full_new x n p


end MAAT.Fock.Cap.AB

#print axioms MAAT.Fock.Cap.AB.full_new
#print axioms MAAT.Fock.Cap.AB.bracket_new
