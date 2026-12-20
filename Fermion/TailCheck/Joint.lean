import TailCheck.Certificate
import TailCheck.Occupation
noncomputable section
namespace MAAT.Fock.Cap.AB
open MAAT.Cone MAAT.Heavy MAAT.Fock.Tail MAAT.Fock.Cut MAAT.Fock.Rigidity MAAT.Fermion MaatisTail
set_option maxHeartbeats 4500000
def v5 (X : Four) := ∑ j ∈ lowerFive, (T X j j - q5 X/5)^2
def rest5 (X : Four) (j : Axis) :=
  q5 (erased X j)-MaatisTail.center (q5 X+1.5*T X j j) (T X j j)
def r0 (q : ℝ) := (967*q-160)/403
def curve5 (q : ℝ) := (-1871*q^2+11168*q+1960)/8060
def spread (X : Four) := ∑ j ∈ lowerFive, (rest5 X j+(moment5 X-r0 (q5 X))/5)^2

theorem joint5 (X : Four) (n : N X=1) (hd : diagD X=52/27) :
    wedgeSq X + 403/20000*(moment5 X-r0 (q5 X))^2 + 403/4000*spread X ≤
      curve5 (q5 X)+373/1612*v5 X := by
  let q := q5 X
  have num : (lowerFive.card:ℝ)=5 := by rw [show lowerFive.card=5 by decide];norm_num
  have zero : ∑ i ∈ lowerFive,(T X i i-q/5) = 0 := by
    rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,num]
    change q-_=0
    ring
  have r : ∑ j ∈ lowerFive, rest5 X j = -(moment5 X-r0 q) := by
    have d := deletion_moment X
    have s : ∑ j ∈ lowerFive,T X j j = q := rfl
    simp only [rest5,MaatisTail.center,Finset.sum_sub_distrib,Finset.sum_add_distrib,
      ← Finset.mul_sum,← Finset.sum_div,Finset.sum_const,nsmul_eq_mul,num,d,s]
    unfold r0 q;ring
  have total : spread X = (∑ j ∈ lowerFive, (rest5 X j)^2) - (moment5 X-r0 q)^2/5 := by
    unfold spread
    simp only [add_sq,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,r,
      Finset.sum_const,nsmul_eq_mul,num]
    unfold q;ring
  have gap (j : Axis) (hj : j ∈ lowerFive) :
      wedgeSq X+403/800*(rest5 X j)^2 ≤
        curve5 q+(1865/1612)*(T X j j-q/5)^2+
          (114*q/403+212/403+1865*q/4030)*(T X j j-q/5) := by
    have z := one_tail X n hd j hj
    unfold MaatisTail.g at z
    unfold rest5 curve5 q
    linarith only [z]
  have z := Finset.sum_le_sum gap
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,num,zero] at z
  unfold v5
  unfold q at z total
  linarith only [z,total]
end MAAT.Fock.Cap.AB
#print axioms MAAT.Fock.Cap.AB.joint5
