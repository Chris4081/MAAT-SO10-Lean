import TailCheck.Correlated
noncomputable section
namespace MAAT.Fock.Cap.AB
open MAAT.Cone MAAT.Heavy MAAT.Fock.Tail MAAT.Fock.Cut MAAT.Fock.Rigidity MAAT.Fermion MaatisTail
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192



def lowDev (X : Four) (j i : Axis) := T (erased X j) i i - 40/61*T X i i -
    (q5 (erased X j)-40/61*(q5 X-T X j j))/4
def highDev (X : Four) (j i : Axis) := 2.5*T X i i-1.5*T (erased X j) i i -
    (2.5*(4-q5 X)-1.5*(4*(1-T X j j)-q5 (erased X j)))/5
def VL (X : Four) (j : Axis) := ∑ i ∈ lowerFive.erase j, (lowDev X j i)^2
def VU (X : Four) (j : Axis) := ∑ i ∈ upperFive, (highDev X j i)^2
lemma varExact (S : Finset Axis) (f : Axis → ℝ) (k : ℝ) (hk:0<k) (card:(S.card:ℝ)=k) :
    (∑i∈S,f i)^2/k + (∑i∈S,(f i-(∑i∈S,f i)/k)^2) = ∑i∈S,(f i)^2 := by
  simp only [sub_sq, Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,
    ← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,card]
  field_simp
  ring

lemma kept (X : Four) (n : N X=1) (hd : diagD X=52/27)
    (j : Axis) (hj : j ∈ lowerFive) :
    wedgeSq X + 403/800*(offset5 X j)^2 + 403/20000*(moment5 X-r0 (q5 X))^2
       +273/488*v5 X + 59/40*VL X j + 3/10*VU X j ≤ curve5 (q5 X)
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

  have r := varExact (lowerFive.erase j)
      (fun i => T Y i i-40/61*T X i i) 4 (by norm_num) (cnt4 j hj)
  have low : (∑ i ∈ lowerFive.erase j, (T Y i i-40/61*T X i i)) =
      q5 Y-40/61*(q5 X-t) := by
    simp only [Finset.sum_sub_distrib,← Finset.mul_sum,partial5 _ j hj,self,sub_zero,t]
  rw [low] at r
  change _ + VL X j = (∑i ∈ lowerFive.erase j,(T Y i i-40/61*T X i i)^2) at r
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
  simp only [rel,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at r
  have er := raw_four X n j hj
  have s := varExact upperFive f 5 (by norm_num) cnt5
  rw [high] at s
  change _ + VU X j = (∑ i ∈ upperFive,(f i)^2) at s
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

theorem rawSym (X : Four) (n : N X=1) (hd : diagD X=52/27) :
    wedgeSq X + 403/20000*(moment5 X-r0 (q5 X))^2 + 273/488*v5 X
       +403/4000*(∑ j ∈ lowerFive,(offset5 X j)^2)
       +59/200*(∑ j ∈ lowerFive,VL X j)+3/50*(∑ j ∈ lowerFive,VU X j) ≤ curve5 (q5 X) := by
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
  have f := Finset.sum_le_sum (kept X n hd)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,
    nsmul_eq_mul,num,exchange_zero] at f
  simp only [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,num] at a b c
  rw [a,b,c] at f
  linarith only [f]
end MAAT.Fock.Cap.AB
#print axioms MAAT.Fock.Cap.AB.rawSym
