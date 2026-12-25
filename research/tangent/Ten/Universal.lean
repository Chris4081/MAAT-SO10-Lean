import Ten.Anchor
noncomputable section
namespace Ten
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect
open scoped ComplexConjugate
set_option maxHeartbeats 6500000

/-- No stationarity hypothesis. The final square is essential. -/
theorem identity_all (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) :
    Var x = W x*(W x - 23/27) + G x + residualSq x 1 := by
  rw [residual_formula x n dg]
  unfold gradient6 G K loadPrice price
  rw [carIdentity x n p dg]
  ring

theorem universal_sign (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) :
    (W x+8/27)*(972*P₂ x-89) =
      27*(Var x - (248/729 + G x + residualSq x 1)) := by
  have q : 972*P₂ x = 58+27*W x := Attack91.score x n p
  rw [q,identity_all x n p dg]
  ring

theorem universal_price (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (q : 89 ≤ 972*P₂ x) :
    248/729 + 18/13*edgeCost x + residualSq x 1 ≤ Var x := by
  have pos := score_positive x n p (by linarith only [q])
  have z : 0 ≤ W x + 8/27 := by linarith only [pos]
  linarith only [universal_sign x n p dg,edge_loss x n p dg q,
    mul_nonneg z (sub_nonneg.mpr q)]

theorem universal_cap (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (test : Var x ≤ 248/729 + 18/13*edgeCost x + residualSq x 1) :
    972*P₂ x ≤ 89 := by
  by_contra! h
  have pos := score_positive x n p (by linarith only [h])
  have z : 0 < W x + 8/27 := by linarith only [pos]
  linarith only [test,universal_sign x n p dg,edge_loss x n p dg h.le,
    mul_pos z (sub_pos.mpr h)]

theorem matched_loss (x : Input) (n : N x = 1) (p : P₁ x = 7/54) (dg : Diag x)
    (k : ℝ) (s : Slope x k) : residualSq x 1 = (k/9)^2*Var x := by
  linarith only [identity_all x n p dg,gap_balance x n p dg k s]

theorem reference_squares :
    residualSq starState 1 = 0 ∧
    ∑ i, CPair.gap (CPair.polar (load starState)) (load starState) 4 i = 64/81 := by
  have d : Diag starState := by
    rw [←phStar]
    exact phDiag _ _ (by norm_num) (Real.sq_sqrt (by norm_num))
  obtain ⟨_,_,_,_,g,_⟩ := reference_check
  rw [matched_loss _ star_data.1.1 star_data.1.2.1 d 0 reference_slope,
    ←gap_squares _ star_data.1.2.1 d,g]
  norm_num

end Ten
#check Ten.identity_all
#print axioms Ten.identity_all
#check Ten.universal_sign
#print axioms Ten.universal_sign
#check Ten.universal_price
#print axioms Ten.universal_price
#check Ten.universal_cap
#print axioms Ten.universal_cap
#check Ten.matched_loss
#print axioms Ten.matched_loss
#check Ten.reference_squares
#print axioms Ten.reference_squares
