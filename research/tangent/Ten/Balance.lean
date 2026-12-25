import Ten.Budget
import Ten.Upper
noncomputable section
namespace Ten
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect
open scoped ComplexConjugate
set_option maxHeartbeats 6500000

/- Squared pair-annihilation norm and the nonnegative CAR remainder. -/
def K (x : Input) := ‖CPair.kill (CPair.polar (load x)) (load x)‖^2
def G (x : Input) := 2 * price x - K x

theorem gap_squares (x : Input) (p : P₁ x = 7/54) (dg : Diag x) :
    8*G x = ∑ i, CPair.gap (CPair.polar (load x)) (load x) 4 i := by
  have eq : ∑ i, t x i ^ 2 = S x := by rw [S_purity,p,dg];norm_num
  rw [CPair.gap_sum _ (load_grade x),polarDown x eq]
  unfold G K price
  norm_num
  ring

theorem gap_nonneg (x : Input) (p : P₁ x = 7/54) (dg : Diag x) : 0 ≤ G x :=
  sub_nonneg.mpr (killUpper x p dg)

theorem contraction_balance (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (k : ℝ) (s : Slope x k) :
    W x * (W x - 31/27) = K x - mu k * (mu k + 2) * Var x := by
  have a := (elNorm x n p dg k s).symm.trans (carIdentity x n p dg)
  have f := budget x n dg k (of_slope x n p dg k s)
  unfold mu price at f
  unfold K mu
  linarith only [f,a]

theorem gap_balance (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (k : ℝ) (s : Slope x k) :
    (1-(k/9)^2)*Var x = W x * (W x - 23/27) + G x := by
  have a := contraction_balance x n p dg k s
  have f := budget x n dg k (of_slope x n p dg k s)
  unfold mu at a f
  unfold G
  linarith only [a,f]

theorem exact_threshold (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (k : ℝ) (s : Slope x k) :
    (W x + 8/27)*(972*P₂ x - 89) =
      27*(Var x - (248/729 + (k/9)^2*Var x + G x)) := by
  have q : 972*P₂ x = 58+27*W x := Attack91.score x n p
  rw [q]
  linarith only [gap_balance x n p dg k s]

theorem exact_sign (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (k : ℝ) (s : Slope x k) :
    972*P₂ x ≤ 89 ↔ Var x ≤ 248/729 + (k/9)^2*Var x + G x := by
  have a := exact_threshold x n p dg k s
  have l : 0 ≤ W x := by
    rw [wedgeWeight]
    unfold CPair.wt
    exact div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
  have b : 0 < W x + 8/27 := by linarith only [l]
  constructor
  · intro j
    linarith only [a,mul_nonpos_of_nonneg_of_nonpos b.le (sub_nonpos.mpr j)]
  · intro j
    by_contra! h
    linarith only [a,j,mul_pos b (sub_pos.mpr h)]

theorem necessary (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (k : ℝ) (s : Slope x k) (q : 89 ≤ 972*P₂ x) :
    248/729 + (k/9)^2*Var x + G x ≤ Var x := by
  have f : 31/27 ≤ W x := by unfold W; linarith only [q, Attack91.score x n p]
  have z : 0 < W x + 8/27 := by linarith only [f]
  linarith only [exact_threshold x n p dg k s, mul_nonneg z.le (sub_nonneg.mpr q)]

end Ten
#check Ten.gap_squares
#print axioms Ten.gap_squares
#check Ten.gap_nonneg
#print axioms Ten.gap_nonneg
#check Ten.contraction_balance
#print axioms Ten.contraction_balance
#check Ten.gap_balance
#print axioms Ten.gap_balance
#check Ten.exact_threshold
#print axioms Ten.exact_threshold
#check Ten.exact_sign
#print axioms Ten.exact_sign
#check Ten.necessary
#print axioms Ten.necessary
