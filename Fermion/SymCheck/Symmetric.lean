import SymCheck.Kept
noncomputable section
namespace MAAT.Fock.Cap.AB
open MAAT.Cone MAAT.Heavy MAAT.Fock.Tail MAAT.Fock.Cut MAAT.Fock.Rigidity MAAT.Fermion
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
def hpair (X : Four) (j i : Axis) := offset5 X i/3 + offset5 X j/12 - lowDev X j i
def hsq (X : Four) := ∑ j ∈ lowerFive,∑ i ∈ lowerFive.erase j, (hpair X j i)^2
lemma hp_sym (X : Four) (j i : Axis) : hpair X j i = hpair X i j := by
  have p := co_occurrence X j i
  unfold loss at p
  unfold hpair lowDev offset5
  linarith only [p]
lemma sum_b (X : Four) : ∑ j ∈ lowerFive,offset5 X j = 0 := by
  have u : ∑ j ∈ lowerFive,T X j j = q5 X := rfl
  simp only [offset5,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    Finset.sum_const,nsmul_eq_mul,show lowerFive.card=5 by decide,deletion_moment,u]
  push_cast
  ring
lemma hp_row (X : Four) (j : Axis) (hj : j ∈ lowerFive) :
    ∑ i ∈ lowerFive.erase j, hpair X j i = 0 := by
  have a := Finset.add_sum_erase lowerFive (offset5 X) hj
  rw [sum_b] at a
  simp only [hpair,lowDev,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    Finset.sum_const,nsmul_eq_mul,cnt4 j hj,← Finset.sum_div,partial5 _ j hj,erase_self]
  linarith only [a]
lemma symmetry_sum (f : Axis → Axis → ℝ) :
    (∑ j ∈ lowerFive, ∑ i ∈ lowerFive.erase j,f j i) =
    (∑ i ∈ lowerFive, ∑ j ∈ lowerFive.erase i,f j i) := by
  have a (g : Axis → Axis → ℝ) :
      (∑ j ∈ lowerFive, ∑ i ∈ lowerFive.erase j,g j i) =
      (∑ j ∈ lowerFive, ∑ i ∈ lowerFive,g j i) - ∑ j ∈ lowerFive,g j j := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [eq_sub_iff_add_eq,add_comm]
    exact Finset.add_sum_erase _ _ hj
  rw [a f,a (fun j i => f i j),Finset.sum_comm]
lemma split_sq (X : Four) : (∑ j ∈ lowerFive,VL X j) =
    hsq X + 5/12*(∑ j ∈ lowerFive,(offset5 X j)^2) := by
  let b := offset5 X
  have row (j : Axis) (hj : j ∈ lowerFive) :
      VL X j = (∑ i ∈ lowerFive.erase j,(hpair X j i)^2) +
      (1/9)*(∑ i ∈ lowerFive,(b i)^2) - 5/36*(b j)^2 -
      2/3*(∑ i ∈ lowerFive.erase j,b i*hpair X j i) := by
    have d (i : Axis) : (lowDev X j i)^2 = (hpair X j i)^2 + (1/9)*(b i)^2 +
        (b j/18)*b i+(b j)^2/144-2/3*(b i*hpair X j i)-(b j/6)*hpair X j i := by
      unfold hpair b
      ring
    have a := Finset.add_sum_erase lowerFive b hj
    rw [show (∑ i ∈ lowerFive,b i)=0 from sum_b X] at a
    have e := Finset.add_sum_erase lowerFive (fun i => (b i)^2) hj
    simp only [VL,d,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
      Finset.sum_const,nsmul_eq_mul,cnt4 j hj,hp_row X j hj]
    rw [show (∑ i ∈ lowerFive.erase j,b i) = -b j by linarith only [a]]
    linarith only [e]
  have z : (∑ j ∈ lowerFive,∑ i ∈ lowerFive.erase j, b i*hpair X j i)=0 := by
    rw [symmetry_sum (fun j i => b i*hpair X j i)]
    apply Finset.sum_eq_zero
    intro i hi
    rw [← Finset.mul_sum,show (∑ j ∈ lowerFive.erase i,hpair X j i)=0 by
      simp_rw [fun j => hp_sym X j i]
      exact hp_row X i hi,mul_zero]
  have a := Finset.sum_congr rfl row
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    Finset.sum_const,nsmul_eq_mul,show lowerFive.card=5 by decide,z] at a
  rw [a]
  unfold hsq b
  push_cast
  ring
theorem symmetric5 (X : Four) (n : N X=1) (hd : diagD X=52/27) :
    wedgeSq X + 403/20000*(moment5 X-r0 (q5 X))^2 + 273/488*v5 X
       +671/3000*(∑ j ∈ lowerFive,(offset5 X j)^2)
       +59/200*hsq X+3/50*(∑ j ∈ lowerFive,VU X j) ≤ curve5 (q5 X) := by
  linarith only [rawSym X n hd,split_sq X]
end MAAT.Fock.Cap.AB
#print axioms MAAT.Fock.Cap.AB.symmetric5
