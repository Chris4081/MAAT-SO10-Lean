import Ten.Squares
noncomputable section
namespace Ten
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect
open scoped ComplexConjugate
set_option maxHeartbeats 6500000

def loadPrice (x : Input) := price x + 4/27*W x
def optimal (x : Input) := loadPrice x / (2*Var x)

theorem residual_formula (x : Input) (n : N x = 1) (dg : Diag x) (m : ℝ) :
    residualSq x m = ‖gradient6 x‖^2 - W x^2 - m*loadPrice x + m^2*Var x := by
  rw [residual_split x n dg]
  unfold gradient6 loadPrice
  rw [polarPair,pairWeighted x n,Complex.ofReal_re,Complex.ofReal_re]
  ring

theorem residual_square (x : Input) (n : N x = 1) (dg : Diag x) (m : ℝ) :
    4*Var x*((W x + 8/27)*(31/27-W x) - residualSq x m) =
      scalarDeficit x - (2*m*Var x-loadPrice x)^2 := by
  rw [residual_formula x n dg]
  unfold gradient6 scalarDeficit loadPrice
  ring

theorem variance_regular (x : Input) (n : N x = 1) (dg : Diag x) (pos : 0 < W x) :
    0 < Var x := by
  have a : 0 ≤ price x := Finset.sum_nonneg fun i _ =>
    mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (weight_le x i))
  have b : 0 < loadPrice x := by unfold loadPrice; linarith only [a,pos]
  have z : 0 ≤ Var x :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  by_contra! h
  have hz := le_antisymm h z
  let m := (‖gradient6 x‖^2 + 1)/loadPrice x
  have u := residual_nonneg x m
  rw [residual_formula x n dg,hz,show m*loadPrice x = ‖gradient6 x‖^2 + 1 from
    div_mul_cancel₀ _ b.ne'] at u
  linarith only [u,sq_nonneg (W x)]

theorem fitted (x : Input) (n : N x = 1) (dg : Diag x) (pos : 0 < W x) :
    2*optimal x*Var x = loadPrice x := by
  have v := variance_regular x n dg pos
  unfold optimal
  field_simp

theorem orthogonal (x : Input) (n : N x = 1) (dg : Diag x) (pos : 0 < W x)
    (m : ℝ) : residualSq x m = residualSq x (optimal x) + (m-optimal x)^2*Var x := by
  rw [residual_formula x n dg,residual_formula x n dg,← fitted x n dg pos]
  ring

theorem fitted_identity (x : Input) (n : N x = 1) (dg : Diag x) (pos : 0 < W x) :
    scalarDeficit x =
    4*Var x*((W x + 8/27)*(31/27-W x) - residualSq x (optimal x)) := by
  rw [residual_square x n dg,fitted x n dg pos,sub_self];ring

theorem projected_bound (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (test : 0 ≤ scalarDeficit x) :
    972*P₂ x ≤ 89 := by
  by_contra! e
  have w : 31/27 < W x := by unfold W; linarith only [e,Attack91.score x n p]
  have pos : 0 < W x := by linarith only [w]
  have v := variance_regular x n dg pos
  rw [fitted_identity x n dg pos] at test
  have z := nonneg_of_mul_nonneg_right test (show 0 < 4*Var x by linarith only [v])
  have g : 0 < W x + 8/27 := by linarith only [pos]
  linarith only [z,residual_nonneg x (optimal x),mul_neg_of_pos_of_neg g (sub_neg.mpr w)]

theorem fitted_eqns (x : Input) (n : N x = 1) (dg : Diag x) (pos : 0 < W x)
    (k : ℝ) (e : Eqns x k) : optimal x = mu k := by
  have v := variance_regular x n dg pos
  have a := fitted x n dg pos
  have b := budget x n dg k e
  unfold loadPrice at a
  exact mul_right_cancel₀ v.ne' (show optimal x*Var x = mu k*Var x from by linarith only [a,b])

end Ten
#check Ten.residual_formula
#print axioms Ten.residual_formula
#check Ten.residual_square
#print axioms Ten.residual_square
#check Ten.variance_regular
#print axioms Ten.variance_regular
#check Ten.fitted
#print axioms Ten.fitted
#check Ten.orthogonal
#print axioms Ten.orthogonal
#check Ten.fitted_identity
#print axioms Ten.fitted_identity
#check Ten.projected_bound
#print axioms Ten.projected_bound
#check Ten.fitted_eqns
#print axioms Ten.fitted_eqns
