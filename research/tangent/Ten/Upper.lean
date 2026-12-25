import Ten.CAR
noncomputable section
namespace Ten
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6300000

theorem killUpper (x : Input) (p : P₁ x = 7/54) (dg : Diag x) :
    ‖CPair.kill (CPair.polar (load x)) (load x)‖^2 ≤
      2*(∑ i, t x i*(W x - w x i)) := by
  have eq : ∑ i, t x i ^ 2 = S x := by rw [S_purity,p,dg];norm_num
  have g := CPair.gap_sum (CPair.polar (load x)) (load_grade x) 4
  have z : 0 ≤ ∑ i, CPair.gap (CPair.polar (load x)) (load x) 4 i :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [g,polarDown x eq] at z
  norm_num at z
  linarith only [z]

end Ten
#check Ten.killUpper
#print axioms Ten.killUpper
