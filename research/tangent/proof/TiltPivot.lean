import TiltTrace
import CrossCriterion

noncomputable section
namespace PairProbe
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Fock16 Connect Ten Finset FrameBudget
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6500000
set_option maxRecDepth 4500

theorem shifted (x : Input) (n : N x = 1) (v : Weight10) (c : ℝ) :
    centered x (fun i => v i - c) = centered x v := by
  have total : ∑ i, t x i = 4 := by
    simp only [t,CPair.occ_sum]
    rw [sum_comm]
    have q : ∑ A, ‖load x A‖^2 = 1 := by rw [←EuclideanSpace.norm_sq_eq,load_norm];exact n
    have d : (4:ℝ) = 4*(∑ A, ‖load x A‖^2) := by rw [q,mul_one]
    rw [d,mul_sum]
    refine sum_congr rfl fun A _ => ?_
    by_cases h : A.card=4
    · simp [sum_ite_mem,h]
    simp [load_grade _ A h]
  funext l
  rw [coord10,coord10]
  congr 1
  simp only [sub_mul,sum_sub_distrib,←mul_sum,total]
  have z : (∑ i : Orb, if i ∈ (numbering l).val then (1:ℝ) else 0) = 4 := by
    simp [sum_ite_mem,(numbering l).property]
  rw [z]
  ring

theorem eight (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (v : Weight10) (z : ∑ i, v i*h x i = 0)
    (i j : Orb) (hi : h x i ≠ 0) (ij : i ≠ j) :
    ∃ a : Weight10, centered x v =
      ∑ l ∈ (univ.erase i).erase j, a l • centered x (rot x l i) := by
  let d : Weight10 := fun m => v m - v j
  have cd : centered x d = centered x v := shifted x n v _
  have s : ∑ l, d l*h x l = 0 := by
    have r := (center_tan x n p dg d).2
    rw [cd,(center_tan x n p dg v).2,z] at r
    linarith
  let a : Weight10 := fun m => d m / h x i
  have eq (m : Orb) : ∑ l, a l * rot x l i m = d m := by
    simp only [rot,a,mul_sub,sum_sub_distrib,mul_ite,mul_zero,sum_ite_eq',
      mem_univ,if_true]
    by_cases e : i=m
    · subst m
      have u : ∑ l, d l/h x i*h x l = 0 := by
        simp_rw [div_mul_eq_mul_div,←sum_div,s,zero_div]
      simp [u,hi]
    simp [e,hi]
  refine ⟨a,?_⟩
  have _ind : j ∈ univ.erase i := by simp [Ne.symm ij]
  have ri : rot x i i = (fun _ => 0) := by funext l;simp [rot]
  have jz : a j = 0 := by simp [a,d]
  have iz : centered x (rot x i i) = 0 := by simp [ri,centered,pushAxis]

  have full : centered x d = ∑ l, a l • centered x (rot x l i) := by
    funext l
    rw [coord10,sum_apply]
    simp only [Pi.smul_apply,coord10,smul_smul,←sum_smul]
    congr 1
    simp only [mul_sum,←mul_assoc]
    rw [sum_comm (f:=fun r m => a r * rot x r i m * _)]
    simp_rw [←sum_mul,eq]
  rw [←cd,full]
  symm
  trans ∑ l ∈ univ.erase i, a l • centered x (rot x l i)
  · simpa only [jz,zero_smul,add_zero] using sum_erase_add _ (fun l => a l • centered x (rot x l i)) _ind
  simpa only [iz,smul_zero,add_zero] using sum_erase_add _ (fun l => a l • centered x (rot x l i)) (mem_univ i)

theorem eight_count (i j : Orb) (ij : i ≠ j) :
    ((univ.erase i).erase j).card = 8 := by
  rw [card_erase_of_mem (by simp [Ne.symm ij]),card_erase_of_mem (mem_univ i)]
  rfl

end PairProbe
#check PairProbe.shifted
#print axioms PairProbe.shifted
#check PairProbe.eight
#print axioms PairProbe.eight
#check PairProbe.eight_count
#print axioms PairProbe.eight_count
