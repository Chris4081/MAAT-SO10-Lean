import SymCheck.Joint
noncomputable section
namespace MAAT.Fock.Cap.AB
open MAAT.Cone MAAT.Heavy MAAT.Fock.Tail MAAT.Fock.Cut MAAT.Fock.Rigidity MAAT.Fermion
set_option maxHeartbeats 6000000
def rowExcess (X : Four) (j : Axis) :=
  2*T X j j - moment5 X/5 + (offset5 X j-124/61*(T X j j-q5 X/5)) - loss X j 0
def selectOne (s : Face) : ℝ := if n5 s+hit 0 s=1 then 1 else 0
lemma single_row (X : Four) (j : Axis) (hj : j ∈ lowerFive) :
    max 0 (rowExcess X j) ≤ ∑ s,(hit j s:ℝ)*selectOne s*measure4 X s := by
  apply max_le
  · apply Finset.sum_nonneg
    intro s _
    unfold selectOne measure4
    split <;> positivity
  have a : rowExcess X j = 2*T X j j-(∑i ∈ lowerFive,loss X j i)-loss X j 0 := by
    simp only [rowExcess,offset5,loss,q5,Finset.sum_sub_distrib]
    ring
  have b : (∑i ∈ lowerFive,loss X j i)=∑ s,(hit j s:ℝ)*(n5 s:ℝ)*measure4 X s := by
    simp only [loss_mass,n5,Nat.cast_sum,Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [a,b,occ_mass,loss_mass,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro s _
  rw [← mul_assoc,← sub_mul,← sub_mul]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have e : (hit j s:ℕ) ≤ 1 := by unfold hit;split <;> decide
  by_cases k : hit j s = 0
  · simp [k]
  have l : n5 s+hit 0 s ≠ 0 := by
    have h : hit j s ≤ n5 s := Finset.single_le_sum (f:=fun i => hit i s)
      (fun i _ => Nat.zero_le _) hj
    omega
  have z : hit j s=1 := by omega
  unfold selectOne
  split
  · next t =>
    have u : (n5 s:ℝ)+(hit 0 s:ℝ)=1 := by exact_mod_cast t
    rw [z];push_cast;linarith
  · next t =>
    have u : (2:ℝ) ≤ (n5 s:ℝ)+(hit 0 s:ℝ) := by
      exact_mod_cast (show 2 ≤ n5 s+hit 0 s by omega)
    rw [z];push_cast;linarith
theorem rows_parity (X : Four) : ∑ j ∈ lowerFive,max 0 (rowExcess X j) ≤ O X := by
  apply (Finset.sum_le_sum (single_row X)).trans
  rw [Finset.sum_comm,occ_odd]
  apply Finset.sum_le_sum
  intro s _
  rw [← Finset.sum_mul,← Finset.sum_mul,← Nat.cast_sum]
  change (n5 s:ℝ)*selectOne s*measure4 X s ≤ _
  by_cases he : amp0 X s=0
  · simp [measure4,he]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have a := occ_level X s he
  unfold selectOne isOdd4
  split
  · next u =>
    rw [if_pos (by omega : deg s=1 ∨ deg s=3),mul_one]
    exact_mod_cast (show n5 s ≤ 1 by omega)
  · split <;> simp
end MAAT.Fock.Cap.AB
#print axioms MAAT.Fock.Cap.AB.rows_parity
