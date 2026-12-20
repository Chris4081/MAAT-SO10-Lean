import FourthCheck.Transfer
import Fourth
noncomputable section
namespace MAAT.Fock.Cap.AB
open MAAT.Cone MAAT.Heavy MAAT.Fock.Tail MAAT.Fock.Cut MAAT.Fock.Rigidity MAAT.Fermion
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
lemma floor4 (X : Four) (j : Axis) (n : N X=1) (hd : diagD X=52/27)
    (hi : 1.38 ≤ wedgeSq X) : 0.187 ≤ T X j j := by
  have a := scaled X j 2 (by norm_num)
  rw [hd] at a
  have b := erased_cap X j
  have c := incident X j
  rw [n] at c
  rw [erase_wedge] at a b
  linarith only [a,b,c,hi,quad_cap X j]

lemma hull4 {W p M a b c d e f g h i j : ℝ} (input : Constraints W p M a b c d e f g h i j)
    (claim : 1.38 ≤ W) (ll : 0.187 ≤ j) :
    2.49 ≤ a+b+c+d ∧ a+b+c+d ≤ 2.76 ∧
    (1-a)^2+(1-b)^2+(1-c)^2+(1-d)^2 ≤ 0.5701+0.48*(a+b+c+d-2.49) := by
  obtain ⟨ord,sum,pur,_,_,_,ha,_⟩ := input
  obtain ⟨o1,o2,o3,o4,o5,o6,o7,o8,o9⟩ := ord
  have hh : a ≤ 0.69 := by
    by_contra! h
    linarith only [h,claim,ha.2,sq_nonneg (a-0.69)]
  let L := a+b+c+d
  have up : a^2+b^2+c^2+d^2 ≤ (0.69+d)*L-4*0.69*d := by
    unfold L
    have est (x : ℝ) (r : d ≤ x) (t : x ≤ 0.69) := mul_nonneg (sub_nonneg.mpr r) (sub_nonneg.mpr t)
    linarith only [est a (by linarith) hh,est b (by linarith) (by linarith),
      est c o3 (by linarith)]
  have lo : e^2+f^2+g^2+h^2+i^2+j^2 ≤ (d+0.187)*(4-L)-6*(0.187)*d := by
    have s : 4-L=e+f+g+h+i+j := by unfold L;linarith only [sum]
    rw [s]
    have est (x : ℝ) (r : 0.187 ≤ x) (t : x ≤ d) := mul_nonneg (sub_nonneg.mpr r) (sub_nonneg.mpr t)
    linarith only [est e (by linarith) o4,est f (by linarith) (by linarith),
      est g (by linarith) (by linarith),est h (by linarith) (by linarith),
      est i (by linarith) (by linarith),est j ll (by linarith)]
  have dl : 4*d ≤ L := by unfold L;linarith only [o1,o2,o3]
  have low : 2.49 ≤ L := by linarith only [up,lo,pur,dl]
  have ld : 0.6225-4.28*(L-2.49) ≤ d := by linarith only [up,lo,pur,low]
  have top : L ≤ 2.76 := by unfold L;linarith only [o1,o2,o3,hh]
  refine ⟨low,show L ≤ _ from by linarith only [top],?_⟩
  have k := mul_nonneg (sub_nonneg.mpr ld) (sub_nonneg.mpr top)
  have ex : (1-a)^2+(1-b)^2+(1-c)^2+(1-d)^2 =
       4-2*L+(a^2+b^2+c^2+d^2) := by unfold L;ring
  change _ ≤ 0.5701+0.48*(L-2.49)
  linarith only [k,ex,up,sq_nonneg (L-2.49),low]


end MAAT.Fock.Cap.AB
