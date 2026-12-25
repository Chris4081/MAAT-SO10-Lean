import Ten.Upper
import Ten.RowMoment

/- Keep the part of the row gap which is orthogonal to the range of
   creation in orbital i. Its cost detects unequal one-body occupations. -/
noncomputable section
namespace Ten
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6300000

theorem downMoment (x : Input) (eq : ∑ i, t x i ^ 2 = S x) (i : Orb) :
    ‖CPair.dn (CPair.polar (load x)) i (load x)‖^2 = rowFirst x i := by
  rw [CPair.dn,CPair.lower_diag _ (load_grade x) (diagGamma x eq),rowFirst]
  refine Finset.sum_congr rfl fun j _ => ?_
  change ‖conj (CPair.coeff (load x) i j)‖^2 * t x j = _
  rw [Complex.norm_conj,missing,mul_comm]

theorem projectedGap (x : Input) (eq : ∑ i, t x i ^ 2 = S x) (i : Orb) :
    16*(rowFirst x i - t x i * (W x - w x i)) ≤
      CPair.gap (CPair.polar (load x)) (load x) 4 i := by
  let z := CPair.polar (load x)
  let d := CPair.dn z i (load x)
  let y := CPair.kill z (load x)
  let g := (4:ℂ) • d + put i y
  have row : ‖CPair.row z i‖^2 = W x - w x i := by
    rw [EuclideanSpace.norm_sq_eq,←missing_row]
    refine Finset.sum_congr rfl fun j _ => ?_
    change ‖conj (CPair.coeff (load x) i j)‖^2 = _
    rw [Complex.norm_conj,missing]
  have skew : take i d = -lower (CPair.row z i) (take i (load x)) := by
    change take i (CPair.dn z i (load x)) = -CPair.dn z i (take i (load x))
    simp only [CPair.dns,map_sum,map_smul,take_take i,smul_neg,Finset.sum_neg_distrib]
  have e : CPair.occ d i ≤ t x i * (W x - w x i) := by
    rw [CPair.occ,skew,norm_neg,mul_comm,←row]
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans_eq (pyth (CPair.row z i) (take i (load x)))
  have zz : put i (put i y) = 0 := by
    ext A : 1
    simp [put_at]
  have gg : ‖put i g‖^2 ≤ ‖g‖^2 := by
    rw [CPair.putnorm]
    exact sub_le_self _ (sq_nonneg _)
  have eg : put i g = (4:ℂ) • put i d := by unfold g; rw [map_add,map_smul,zz,add_zero]
  have d2 : ‖d‖^2 = rowFirst x i := downMoment x eq i
  rw [eg,norm_smul,mul_pow,CPair.putnorm,d2] at gg
  norm_num at gg
  change _ ≤ ‖g‖^2
  linarith only [gg,e]

def imbalance (x : Input) (i : Orb) := t x i * (W x - w x i) - rowFirst x i

theorem balanceSum (x : Input) : ∑ i, imbalance x i = 0 := by
  unfold imbalance rowFirst
  rw [Finset.sum_sub_distrib,Finset.sum_comm (f:=fun i j => t x j * missing x i j)]
  apply sub_eq_zero.mpr
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [←missing_row,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [missing_sym x i j]

theorem killImbalance (x : Input) (p : P₁ x = 7/54) (dg : Diag x) :
    ‖CPair.kill (CPair.polar (load x)) (load x)‖^2 + (∑ i, |imbalance x i|) ≤
      2*(∑ i, t x i*(W x - w x i)) := by
  have eq : ∑ i, t x i ^ 2 = S x := by rw [S_purity,p,dg];norm_num
  have f : (∑ i, 8*(|imbalance x i| - imbalance x i)) ≤
      ∑ i, CPair.gap (CPair.polar (load x)) (load x) 4 i := by
    refine Finset.sum_le_sum fun i _ => ?_
    rcases le_total 0 (imbalance x i) with h|h
    · rw [abs_of_nonneg h,sub_self,mul_zero]
      exact sq_nonneg _
    · rw [abs_of_nonpos h,imbalance]
      linarith only [projectedGap x eq i]
  rw [←Finset.mul_sum,Finset.sum_sub_distrib,balanceSum,CPair.gap_sum _ (load_grade x),
    polarDown x eq] at f
  norm_num at f
  linarith only [f]

end Ten
#check Ten.downMoment
#print axioms Ten.downMoment
#check Ten.projectedGap
#print axioms Ten.projectedGap
#check Ten.balanceSum
#print axioms Ten.balanceSum
#check Ten.killImbalance
#print axioms Ten.killImbalance
