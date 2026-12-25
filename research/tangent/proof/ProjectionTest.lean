import Seven.Final
noncomputable section
namespace SevenAudit
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 4800000

open CPair

theorem var_nonneg (x : Input) : 0 ≤ Var x :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)

theorem normal_fit (x : Input) (n : N x = 1) (dg : Diag x) :
    2*optimal x *Var x = loadPrice x := by
  by_cases h : Var x = 0
  · rw [h,mul_zero]
    by_contra hb
    let m := (‖gradient6 x‖^2+1)/loadPrice x
    have d := residual_nonneg x m
    rw [residual_formula x n dg,h,show m*loadPrice x=‖gradient6 x‖^2+1 from
      div_mul_cancel₀ _ (Ne.symm hb)] at d
    linarith only [d,sq_nonneg (W x)]
  unfold optimal
  field_simp

theorem fitted_all (x : Input) (n : N x = 1) (dg : Diag x) (t : ℝ) :
    residualSq x t = residualSq x (optimal x) + (t-optimal x)^2*Var x := by
  rw [residual_formula x n dg,residual_formula x n dg,←normal_fit x n dg]
  ring

theorem polar_max (x : Input) (n : N x = 1) : ‖gradient6 x‖^2 ≤ 9/5*W x := by
  have wt' : wt (polar (load x)) = W x := by
    rw [wedgeWeight]
    simp only [wt,polar,Complex.norm_conj]
  have h := Seven.raiseFour (polar_alt (load x)) (load_grade x)
  rw [wt',load_norm,show ∑ i, ‖x i‖ ^ 2 = 1 from n,mul_one] at h
  exact h

def margin (x : Input) := (W x+8/27)*(31/27-W x)-residualSq x (optimal x)

theorem margin_one (x : Input) (n : N x = 1) (p : P₁ x = 7/54) (dg : Diag x) :
    margin x = 248/729 + G x - Var x + (1-optimal x)^2*Var x := by
  have e := identity_all x n p dg
  rw [fitted_all x n dg 1] at e
  unfold margin
  linarith only [e]

theorem margin_trial (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (t : ℝ) (hi : t ≤ 1) :
    248/729 - (1-t)*(128/135)*W x - t^2*Var x + t*G x + (t-optimal x)^2*Var x ≤
    margin x := by
  have h := identity_all x n p dg
  rw [residual_formula x n dg] at h
  have a := fitted_all x n dg t
  rw [residual_formula x n dg] at a
  unfold margin
  linarith only [a,congrArg (fun r : ℝ => t*r) h,
    mul_le_mul_of_nonneg_left (polar_max x n) (sub_nonneg.mpr hi)]

theorem margin_small (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (w : W x ≤ 0.411566) : 0 < margin x := by
  have b := margin_trial x n p dg 0.2564 (by norm_num)
  linarith only [b,w,var_cap_exact x n dg,gap_nonneg x p dg,
    mul_nonneg (sq_nonneg (0.2564-optimal x)) (var_nonneg x)]

theorem variance_pass (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (v : Var x ≤ 248/729 + G x) : 0 ≤ margin x := by
  rw [margin_one x n p dg]
  exact add_nonneg (sub_nonneg.mpr v) (mul_nonneg (sq_nonneg _) (var_nonneg x))

theorem reverse_test (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (bad : margin x < 0) :
    0.411566 < W x ∧ 248/729 + G x + (1-optimal x)^2 * Var x < Var x := by
  exact ⟨lt_of_not_ge (fun w => bad.not_ge (margin_small x n p dg w).le),
    by linarith only [bad,margin_one x n p dg]⟩

end SevenAudit
#check SevenAudit.var_nonneg
#print axioms SevenAudit.var_nonneg
#check SevenAudit.normal_fit
#print axioms SevenAudit.normal_fit
#check SevenAudit.fitted_all
#print axioms SevenAudit.fitted_all
#check SevenAudit.polar_max
#print axioms SevenAudit.polar_max
#check SevenAudit.margin_one
#print axioms SevenAudit.margin_one
#check SevenAudit.margin_trial
#print axioms SevenAudit.margin_trial
#check SevenAudit.margin_small
#print axioms SevenAudit.margin_small
#check SevenAudit.variance_pass
#print axioms SevenAudit.variance_pass
#check SevenAudit.reverse_test
#print axioms SevenAudit.reverse_test
