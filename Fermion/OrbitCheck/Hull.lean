import OrbitCheck.Balance
noncomputable section
namespace MAAT.Fock.Cap.AB
open MAAT.Cone MAAT.Heavy MAAT.Fock.Tail MAAT.Fock.Cut MAAT.Fock.Rigidity MAAT.Fermion
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192

lemma hull1368 {W p M a b c d e f g h i j : ℝ} (input : Constraints W p M a b c d e f g h i j)
    (claim : 1.368 ≤ W) (ll : 0.1815 ≤ j) (tail : 0.963 ≤ f+g+h+i+j) :
    2.523 ≤ a+b+c+d ∧ a+b+c+d ≤ 2.776 ∧
    (1-a)^2+(1-b)^2+(1-c)^2+(1-d)^2 ≤ 0.594 := by
  obtain ⟨ord,sum,pur,_,_,_,ha,_⟩ := input
  obtain ⟨o1,o2,o3,o4,o5,o6,o7,o8,o9⟩ := ord
  have hh : a ≤ 0.694 := by
    by_contra! h
    linarith only [h,claim,ha.2,sq_nonneg (a-0.694)]
  let L := a+b+c+d
  have up : a^2+b^2+c^2+d^2 ≤ (0.694+e)*L-4*0.694*e := by
    unfold L
    have est (x : ℝ) (r : e ≤ x) (t : x ≤ 0.694) := mul_nonneg (sub_nonneg.mpr r) (sub_nonneg.mpr t)
    linarith only [est a (by linarith) hh,est b (by linarith) (by linarith),
      est c (by linarith) (by linarith),est d o4 (by linarith)]
  have lo : e^2+f^2+g^2+h^2+i^2+j^2 ≤ (e+0.1815)*(4-L)-6*(0.1815)*e := by
    have s : 4-L=e+f+g+h+i+j := by unfold L;linarith only [sum]
    rw [s]
    have est (x : ℝ) (r : 0.1815 ≤ x) (t : x ≤ e) := mul_nonneg (sub_nonneg.mpr r) (sub_nonneg.mpr t)
    linarith only [est f (by linarith) o5,est g (by linarith) (by linarith),
      est h (by linarith) (by linarith),est i (by linarith) (by linarith),est j ll (by linarith)]
  have dl : 4*e ≤ L := by unfold L;linarith only [o1,o2,o3,o4]
  have low : 2.46 ≤ L := by linarith only [up,lo,pur,dl]
  have bot : 2.523 ≤ L := by
    by_cases small : e ≤ 0.4
    · linarith only [up,lo,pur,small]
    have tt : 0 ≤ 3.037-L-e := by unfold L; linarith only [sum,tail]
    have m := mul_nonneg (sub_nonneg.mpr (le_of_not_ge small)) tt
    have n := mul_nonneg (sub_nonneg.mpr low) tt
    have sq : f^2+g^2+h^2+i^2+j^2 ≤ (4-L-e-4*0.1815)^2+4*(0.1815)^2 := by
      have s : 4-L-e=f+g+h+i+j := by unfold L;linarith only [sum]
      rw [s]
      have r : 0 ≤ j-0.1815 := sub_nonneg.mpr ll
      have q : 0 ≤ i-0.1815 := by linarith only [ll,o9]
      have w : 0 ≤ h-0.1815 := by linarith only [ll,o8,o9]
      have z : 0 ≤ g-0.1815 := by linarith only [ll,o7,o8,o9]
      have v : 0 ≤ f-0.1815 := by linarith only [ll,o6,o7,o8,o9]
      linarith only [mul_nonneg v z,mul_nonneg v w,mul_nonneg v q,mul_nonneg v r,
        mul_nonneg z w,mul_nonneg z q,mul_nonneg z r,mul_nonneg w q,mul_nonneg w r,mul_nonneg q r]
    linarith only [up,sq,pur,m,n,tt,low,le_of_not_ge small]
  have top : L ≤ 2.776 := by unfold L;linarith only [o1,o2,o3,hh]
  refine ⟨bot,top,?_⟩
  have lowd : L-3*0.694 ≤ d := by unfold L;linarith only [hh,o1,o2]
  have uu : a^2+b^2+c^2+d^2 ≤ (0.694+d)*L-4*0.694*d := by
    unfold L
    have est (x : ℝ) (r : d ≤ x) (t : x ≤ 0.694) := mul_nonneg (sub_nonneg.mpr r) (sub_nonneg.mpr t)
    linarith only [est a (by linarith) hh,est b (by linarith) (by linarith),
      est c o3 (by linarith)]
  have ex : (1-a)^2+(1-b)^2+(1-c)^2+(1-d)^2 =
       4-2*L+(a^2+b^2+c^2+d^2) := by unfold L;ring
  linarith only [uu,ex,bot,mul_nonneg (sub_nonneg.mpr lowd) (sub_nonneg.mpr top),
    mul_nonneg (sub_nonneg.mpr bot) (sub_nonneg.mpr top)]

end MAAT.Fock.Cap.AB
#print axioms MAAT.Fock.Cap.AB.hull1368
