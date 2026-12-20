import TailCheck.Average
noncomputable section
namespace MAAT.Fock.Cap.AB
open MAAT.Cone MAAT.Heavy MAAT.Fock.Tail MAAT.Fock.Cut MAAT.Fock.Rigidity MAAT.Fermion
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
def exchange5 (X : Four) (j : Axis) :=
  ∑ i ∈ lowerFive, (T X i i-T X j j)*loss X j i

lemma co_occurrence (X : Four) (i j : Axis) : loss X j i = loss X i j := by
  have e (k : Axis) : erased X k = dilate X k 0 := by funext a;simp [erased,dilate]
  simp only [loss,one_mass,e,br,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro s _
  by_cases a : i ∈ s <;> by_cases b : j ∈ s <;> simp [a,b,mask,amp_dilate]

theorem exchange_zero (X : Four) : ∑ j ∈ lowerFive,exchange5 X j=0 := by
  unfold exchange5
  apply eq_zero_of_neg_eq
  rw [← Finset.sum_neg_distrib,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [co_occurrence X j i]
  ring

lemma centered_cross (X : Four) (j : Axis) (hj : j ∈ lowerFive) :
    (∑ i ∈ lowerFive.erase j, T X i i*T (erased X j) i i) =
    v5 X+(q5 X)^2/5-(T X j j)^2-
    T X j j*(q5 X-T X j j-q5 (erased X j))-exchange5 X j := by
  have ex (i : Axis) : (T X i i-T X j j)*loss X j i =
      (T X i i)^2-T X i i*T (erased X j) i i-
      T X j j*(T X i i-T (erased X j) i i) := by unfold loss;ring
  have h : (∑ i ∈ lowerFive.erase j,(T X i i)^2) =
      (∑ i ∈ lowerFive,(T X i i)^2)-(T X j j)^2 := by
    rw [eq_sub_iff_add_eq,add_comm]
    exact Finset.add_sum_erase lowerFive (fun i => (T X i i)^2) hj
  have num : (lowerFive.card:ℝ)=5 := by rw [show lowerFive.card=5 by decide];norm_num
  have z : ∑ i ∈ lowerFive,T X i i = q5 X := rfl
  have v : v5 X = (∑ i ∈ lowerFive,(T X i i)^2) - (q5 X)^2/5 := by
    simp only [v5,sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      ← Finset.mul_sum,← Finset.sum_mul,Finset.sum_const,nsmul_eq_mul,num,z]
    ring
  rw [exchange5,← Finset.add_sum_erase lowerFive _ hj,v,sub_self,zero_mul,zero_add]
  simp only [ex,Finset.sum_sub_distrib,← Finset.mul_sum,h,
    partial5 _ j hj,erase_self]
  ring
end MAAT.Fock.Cap.AB
#print axioms MAAT.Fock.Cap.AB.exchange_zero
