import TailCheck.Joint
noncomputable section
namespace MAAT.Fock.Cap.AB
open MAAT.Cone MAAT.Heavy MAAT.Fock.Tail MAAT.Fock.Cut MAAT.Fock.Rigidity MAAT.Fermion MaatisTail
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def v4 (X : Four) (j : Axis) := (∑ i ∈ lowerFive.erase j,(T X i i)^2)-
    (q5 X-T X j j)^2/4
theorem variance_tail (X : Four) (n : N X=1) (hd : diagD X=52/27)
    (j : Axis) (hj : j ∈ lowerFive) :
    wedgeSq X + 403/800*(rest5 X j)^2 + (60/59)*v4 X j ≤
      MaatisTail.g (q5 X+1.5*T X j j) (T X j j) := by
  let Y := erased X j
  let t := T X j j
  let f (i : Axis) := 2.5*T X i i-1.5*T Y i i
  have self : T Y j j=0 := erase_self X j
  have nt : N Y=1-t := by rw [← n];exact erase_norm X j
  have low : (∑ i ∈ lowerFive.erase j, f i)=2.5*(q5 X-t)-1.5*q5 Y := by
    simp only [f,Finset.sum_sub_distrib,← Finset.mul_sum,partial5 _ j hj,self,sub_zero,t]
  have high : (∑ i ∈ upperFive,f i)=2.5*(4-q5 X)-1.5*(4*(1-t)-q5 Y) := by
    have a := two_groups (fun i => T X i i)
    have b := two_groups (fun i => T Y i i)
    rw [axis_total,n] at a
    rw [axis_total,nt] at b
    simp only [f,Finset.sum_sub_distrib,← Finset.mul_sum]
    unfold q5
    linarith only [a,b]
  have r := squares_group (lowerFive.erase j)
      (fun i => T Y i i-45/59*T X i i) 4 (by norm_num) (cnt4 j hj)
  have rel (i : Axis) : (T Y i i-45/59*T X i i)^2 =
      (4/59)*(3*(f i)^2 + 8*(T Y i i)^2 - (600/59)*(T X i i)^2) := by unfold f;ring
  simp only [rel,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
      partial5 _ j hj,self,sub_zero] at r
  have er := raw_four X n j hj
  have s := squares_group upperFive f 5 (by norm_num) cnt5
  rw [high] at s
  have ax : f j=2.5*t := by simp [f,self,t]
  have z := two_groups (fun i => (f i)^2)
  rw [← Finset.add_sum_erase lowerFive _ hj,ax] at z
  have eq (i : Axis) : (f i)^2 = 2.5*(T X i i)^2+
      1.5*(2.5*(loss X j i)^2-(T Y i i)^2) := by unfold f loss Y;ring
  have mass : ∑ i, T X i i ^2 = 56/27 := by unfold diagD at hd;rw [n] at hd;linarith
  have key : ∑ i,(f i)^2=2.5*(56/27)+1.5*(2.5*(4*t^2-quad X j)-
       (4*(1-t)^2-diagD Y)) := by
    simp only [eq,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,mass,quad,diagD,nt]
    unfold t; ring
  have sc := scaled X j 2.5 (by norm_num)
  rw [hd,erase_wedge] at sc
  unfold rest5 MaatisTail.center MaatisTail.g v4
  unfold t Y at *
  linarith only [sc,key,z,r,s,er]
end MAAT.Fock.Cap.AB
#print axioms MAAT.Fock.Cap.AB.variance_tail
