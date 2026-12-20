import TailCheck.Split
noncomputable section
namespace MAAT.Fock.Cap.AB
open MAAT.Cone MAAT.Heavy MAAT.Fock.Tail MAAT.Fock.Cut MAAT.Fock.Rigidity MAAT.Fermion
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
def n5 (s : Face) := ∑ i ∈ lowerFive, hit i s
def measure4 (X : Four) (s : Face) := (amp0 X s)^2
def moment5 (X : Four) := ∑ s, (n5 s : ℝ)^2 * measure4 X s
def isOdd4 (s : Face) : ℝ := if deg s=1 ∨ deg s=3 then 1 else 0

lemma occ_mass (X : Four) (i : Axis) :
    T X i i=∑ s, (hit i s : ℝ)*measure4 X s := by
  rw [one_mass,br]
  apply Finset.sum_congr rfl
  intro s _
  by_cases a : i ∈ s <;> simp [hit,measure4,mask,a,pow_two]

lemma occ_first (X : Four) : q5 X=∑ s, (n5 s : ℝ)*measure4 X s := by
  simp only [q5,occ_mass,n5,Nat.cast_sum,Finset.sum_mul]
  rw [Finset.sum_comm]

lemma occ_odd (X : Four) : O X=∑ s, isOdd4 s*measure4 X s := by
  simp only [O,massAt,← amp_norm,en,br,← Finset.sum_add_distrib,amp_block]
  apply Finset.sum_congr rfl
  intro s _
  have g := limit s
  interval_cases h : deg s <;> norm_num [h,isOdd4,measure4,pow_two]

lemma occ_level (X : Four) (s : Face) (ne : amp0 X s ≠ 0) : n5 s+hit 0 s+deg s=4 := by
  have lev : ∑ k, put k (take k (amp0 X)) = (↑(4:ℕ):ℝ) • amp0 X := amp0_level X
  have eq := congrFun lev s
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at eq
  have single (i : Axis) : put i (take i (amp0 X)) s=(hit i s:ℝ)*amp0 X s := by
    by_cases h : i ∈ s <;> simp [put_take_at,hit,h]
  simp only [single,← Finset.sum_mul] at eq
  have t := mul_right_cancel₀ ne eq
  rw [← two_groups] at t
  have up : ∑ i ∈ upperFive, (hit i s:ℝ) = (hit 0 s:ℝ)+deg s := by
    unfold upperFive deg
    rw [Finset.sum_insert (by decide : (0:Axis) ∉ ({6,7,8,9}:Finset Axis)),
        Finset.sum_insert (by decide : (6:Axis) ∉ ({7,8,9}:Finset Axis)),
        Finset.sum_insert (by decide : (7:Axis) ∉ ({8,9}:Finset Axis)),
        Finset.sum_insert (by decide : (8:Axis) ∉ ({9}:Finset Axis)),Finset.sum_singleton]
    push_cast; ring
  rw [up,← Nat.cast_sum,← add_assoc,← Nat.cast_add,← Nat.cast_add] at t
  exact_mod_cast t

theorem deletion_moment (X : Four) :
    (∑ j ∈ lowerFive, q5 (erased X j)) = 5*q5 X-moment5 X := by
  have del (j : Axis) (s : Face) : measure4 (erased X j) s=(1-(hit j s:ℝ))*measure4 X s := by
    have e : erased X j = dilate X j 0 := by funext a;simp [erased,dilate]
    rw [e,measure4,amp_dilate]
    by_cases a : j ∈ s <;> simp [a,hit,measure4]
  simp only [occ_first,del,moment5,Finset.mul_sum,← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [← Finset.mul_sum,← Finset.sum_mul,Finset.sum_sub_distrib,
      Finset.sum_const,show lowerFive.card=5 by decide,← Nat.cast_sum]
  unfold n5
  norm_num
  ring
end MAAT.Fock.Cap.AB
#print axioms MAAT.Fock.Cap.AB.deletion_moment
