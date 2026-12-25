import Ten.Budget
import Ten.RowMoment

/- This pairing uses no stationarity or purity hypothesis. The diagonal
   orbital weights are computed in the chosen coordinates. -/
noncomputable section
namespace Ten
open FieldHessian Paper16 Purity16 Fock16 Connect
open DeletionFock16 (pair pair_put pair_neg10)
open scoped ComplexConjugate
set_option maxHeartbeats 6500000

theorem weightedCoord (x : Input) (A : Finset Orb) :
    load (weighted x) A = (occSum x A : ℂ) * load x A := by
  by_cases h : A.card = 4
  · rw [load_at _ ⟨A,h⟩,load_at x ⟨A,h⟩,weighted,Equiv.apply_symm_apply]
  · rw [load_grade _ A h,load_grade x A h,mul_zero]

theorem weightedMixed (x : Input) (n : N x = 1) (a b : Orb) :
    2 * pair (put b (load x)) (put a (load (weighted x))) =
      ((4-t x a-t x b : ℝ) : ℂ) * CPair.coeff (load x) a b := by
  have E : weightedRow x 0 = load (weighted x) := by
    ext A : 1
    rw [weightedCoord]
    simp [weightedRow]
  have z := row_polar x n 0 b a
  rw [E,mul_zero,zero_add,sub_right_comm] at z
  rw [pair_neg10,← pair_put b,pc b a,map_neg,LinearMap.neg_apply,neg_neg,pair_put]
  exact z

theorem weightedSum (x : Input) :
    (∑ a, ∑ b, (4-t x a-t x b)*missing x a b/4) = 2*W x-price x/2 := by
  have h : (∑ a, ∑ b, t x a*missing x a b) = price x := by
    simp only [← Finset.mul_sum,missing_row,price]
  have g : (∑ a, ∑ b, t x b*missing x a b) = price x := by
    rw [Finset.sum_comm,← h]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [missing_sym]
  simp only [← Finset.sum_div,sub_mul,Finset.sum_sub_distrib,h,g]
  simp only [← Finset.mul_sum,missing_total]
  ring

theorem pairWeighted (x : Input) (n : N x = 1) :
    pair (CPair.make (CPair.polar (load x)) (load x)) (load (weighted x)) =
      ((2*W x-price x/2 : ℝ) : ℂ) := by
  rw [← weightedSum x]
  simp only [CPair.make,CPair.ups,map_smul,map_sum,LinearMap.sum_apply,LinearMap.smul_apply,
    smul_eq_mul,Complex.ofReal_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [pair_put,CPair.polar,Complex.ofReal_div,Complex.ofReal_mul,missing,
    Complex.sq_norm,←Complex.mul_conj,Complex.ofReal_ofNat]
  linear_combination (conj (CPair.coeff (load x) a b)/4) * weightedMixed x n a b

end Ten
#check Ten.weightedCoord
#print axioms Ten.weightedCoord
#check Ten.weightedMixed
#print axioms Ten.weightedMixed
#check Ten.weightedSum
#print axioms Ten.weightedSum
#check Ten.pairWeighted
#print axioms Ten.pairWeighted
