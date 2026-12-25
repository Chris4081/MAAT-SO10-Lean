import OrbitMixed

noncomputable section
namespace FrameBudget
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single Rest BasisF Finset LinearF Audit
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6500000
set_option maxRecDepth 4500

open scoped Matrix Matrix.Norms.Operator
open NormedSpace

theorem min_deriv (x : Input) (m : LeastFrame x) (A : Mat) (h : star A = -A) :
    fderiv ℝ (ambient x) 1 A = 0 := by
  let f := fun t : ℝ => ambient x (exp ℝ (t • A))
  have a : IsLocalMin f 0 := by
    apply Filter.Eventually.of_forall
    intro t
    change oneMass (Cut16.move (flow A 0) x) ≤ oneMass (Cut16.move (flow A t) x)
    rw [flow_zero,AffineAttainment.id_move]
    exact m _ (flow_unitary A h t)
  have p := ((ambient_smooth x).differentiable (by norm_num)
    (exp ℝ ((0:ℝ) • A))).hasFDerivAt.comp_hasDerivAt 0 (exp_at A)
  rw [Function.comp_def] at p
  simpa only [zero_smul,exp_zero] using a.hasDerivAt_eq_zero p

theorem commute_deriv (x : Input) (m : LeastFrame x) (c d : Params) :
    fderiv ℝ (ambient x) 1 (gen c * gen d) =
      fderiv ℝ (ambient x) 1 (gen d * gen c) := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply min_deriv x m
  rw [star_sub,star_mul,star_mul,skewAdjoint.mem_iff.mp (skew_gen c),
    skewAdjoint.mem_iff.mp (skew_gen d),neg_mul_neg,neg_mul_neg,neg_sub]

theorem ordered_second (x : Input) (c d : Params) :
    response x c (vel x d) =
      fderiv ℝ (fderiv ℝ (ambient x)) 1 (gen d) (gen c) +
      fderiv ℝ (ambient x) 1 (gen c * gen d) := by
  have sm : ContDiff ℝ 1 (fderiv ℝ (ambient x)) := (ambient_smooth x).fderiv_right (by norm_num)
  have a := (sm.differentiable le_rfl (exp ℝ ((0:ℝ) • gen d))).hasFDerivAt.comp_hasDerivAt 0 (exp_at (gen d))
  have b := a.clm_apply ((exp_at (gen d)).const_mul (gen c))
  have h := tangent_force x c d
  simp only [shift,chart,ordered] at h
  simp only [Function.comp_def,zero_smul,exp_zero,mul_one] at b
  exact h.unique b

theorem mixed (x : Input) (m : LeastFrame x) (c d : Params) :
    response x c (vel x d) = orbitH x c d := by
  have eq : response x c (vel x d) = response x d (vel x c) := by
    rw [ordered_second,ordered_second,commute_deriv x m c d]
    have h : IsSymmSndFDerivAt ℝ (ambient x) 1 :=
      (ambient_smooth x).contDiffAt.isSymmSndFDerivAt (by simp)
    exact congrArg (· + fderiv ℝ (ambient x) 1 (gen d * gen c)) (h (gen d) (gen c))
  have e := diagonal x (c+d)
  have a : vel x (c+d) = vel x c + vel x d := map_add (fderiv ℝ (shift x) 0) c d
  simp only [a,map_add,ContinuousLinearMap.add_apply] at e
  linarith only [e,diagonal x c,diagonal x d,eq,LinearF.symmetric x c d]

end FrameBudget
#check FrameBudget.min_deriv
#print axioms FrameBudget.min_deriv
#check FrameBudget.commute_deriv
#print axioms FrameBudget.commute_deriv
#check FrameBudget.ordered_second
#print axioms FrameBudget.ordered_second
#check FrameBudget.mixed
#print axioms FrameBudget.mixed
