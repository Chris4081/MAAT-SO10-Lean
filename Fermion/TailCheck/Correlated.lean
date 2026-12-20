import TailCheck.Exchange
noncomputable section
namespace MAAT.Fock.Cap.AB
open MAAT.Cone MAAT.Heavy MAAT.Fock.Tail MAAT.Fock.Cut MAAT.Fock.Rigidity MAAT.Fermion MaatisTail
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192


def offset5 (X : Four) (j : Axis) := q5 (erased X j) - (q5 X-moment5 X/5) +
   124/61*(T X j j-q5 X/5)

lemma corrected (X : Four) (n : N X=1) (hd : diagD X=52/27)
    (j : Axis) (hj : j ∈ lowerFive) :
    wedgeSq X + 403/800*(offset5 X j)^2 + 403/20000*(moment5 X-r0 (q5 X))^2
       +273/488*v5 X ≤ curve5 (q5 X)
       +6805/3721*((T X j j-q5 X/5)^2-v5 X/5)
       +(12493*moment5 X/30500-5301*q5 X/15250+18/25)*(T X j j-q5 X/5)
       +(403*moment5 X/2000-967*q5 X/2000+2/25)*(q5 (erased X j)-(q5 X-moment5 X/5))
       -77/244*exchange5 X j := by
  let Y := erased X j
  let t := T X j j
  let f (i : Axis) := 2.5*T X i i-1.5*T Y i i
  have self : T Y j j=0 := erase_self X j
  have nt : N Y=1-t := by rw [← n];exact erase_norm X j
  have high : (∑ i ∈ upperFive,f i)=2.5*(4-q5 X)-1.5*(4*(1-t)-q5 Y) := by
    have a := two_groups (fun i => T X i i)
    have b := two_groups (fun i => T Y i i)
    rw [axis_total,n] at a
    rw [axis_total,nt] at b
    simp only [f,Finset.sum_sub_distrib,← Finset.mul_sum]
    unfold q5
    linarith only [a,b]

  have r := squares_group (lowerFive.erase j)
      (fun i => T Y i i-40/61*T X i i) 4 (by norm_num) (cnt4 j hj)
  have rel (i : Axis) : (T Y i i-40/61*T X i i)^2 =
      (4/59)*(3*(f i)^2 + 8*(T Y i i)^2 - (184675/14884)*(T X i i)^2
        +385/122*(T X i i*T Y i i)) := by unfold f;ring
  have num : (lowerFive.card:ℝ)=5 := by rw [show lowerFive.card=5 by decide];norm_num
  have sum : ∑ i ∈ lowerFive,T X i i = q5 X := rfl
  have v : v5 X = (∑ i ∈ lowerFive,(T X i i)^2) - (q5 X)^2/5 := by
    simp only [v5,sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      ← Finset.mul_sum,← Finset.sum_mul,Finset.sum_const,nsmul_eq_mul,num,sum]
    ring
  have h : (∑ i ∈ lowerFive.erase j,(T X i i)^2) =
      v5 X+(q5 X)^2/5-(T X j j)^2 := by
    rw [v,sub_add_cancel,eq_sub_iff_add_eq,add_comm]
    exact Finset.add_sum_erase lowerFive (fun i => (T X i i)^2) hj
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
  have cross := centered_cross X j hj
  unfold t Y at *
  unfold offset5 curve5 r0
  linarith only [sc,key,z,r,s,er,h,cross]

theorem correlated5 (X : Four) (n : N X=1) (hd : diagD X=52/27) :
    wedgeSq X + 403/20000*(moment5 X-r0 (q5 X))^2 + 273/488*v5 X
       +403/4000*(∑ j ∈ lowerFive,(offset5 X j)^2) ≤ curve5 (q5 X) := by
  have num : (lowerFive.card:ℝ)=5 := by rw [show lowerFive.card=5 by decide];norm_num
  have a : ∑ j ∈ lowerFive,(T X j j-q5 X/5)=0 := by
    rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,num]
    change q5 X-_=0
    ring
  have b : ∑ j ∈ lowerFive,(q5 (erased X j)-(q5 X-moment5 X/5))=0 := by
    rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,num,deletion_moment];ring
  have c : ∑ j ∈ lowerFive, ((T X j j-q5 X/5)^2-v5 X/5)=0 := by
    rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,num]
    change v5 X-_=0
    ring
  have f := Finset.sum_le_sum (corrected X n hd)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,
    nsmul_eq_mul,num,exchange_zero] at f
  simp only [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,num] at a b c
  rw [a,b,c] at f
  linarith only [f]
end MAAT.Fock.Cap.AB
#print axioms MAAT.Fock.Cap.AB.correlated5
