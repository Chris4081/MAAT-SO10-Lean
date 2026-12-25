import OrbitTangent

noncomputable section
namespace FrameBudget
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single Rest BasisF Finset LinearF Audit
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6500000
set_option maxRecDepth 4500
theorem two_tensor (a : Purity16.Four) : ContDiff ℝ 2 (fun x : Input => tensorX x a) := by
  unfold tensorX Purity16.tensor
  apply ContDiff.div_const
  apply contDiff_const.mul
  change ContDiff ℝ 2 (fun x : Input =>
    if hs : (supp a).card = 4 then x (numbering.symm ⟨supp a,hs⟩) else 0)
  by_cases h : (supp a).card = 4
  · simp only [dif_pos h]
    exact contDiff_apply ℝ ℂ _
  · simp only [dif_neg h]
    exact contDiff_const

theorem two_w : ContDiff ℝ 2 W := by
  rw [show W = fun x => wedgeSq (tensorX x) from funext W_tensor]
  unfold wedgeSq
  apply ContDiff.div_const
  apply ContDiff.sum
  intro i _
  apply ContDiff.norm_sq ℂ
  unfold antisym Purity16.term copies
  apply ContDiff.sum
  intro j _
  exact contDiff_const.mul ((two_tensor _).mul (two_tensor _))

theorem two_s : ContDiff ℝ 2 S := by
  rw [funext s_trace]
  apply ContDiff.sum
  intro i _
  apply ContDiff.sum
  intro j _
  apply ContDiff.norm_sq ℂ
  simp only [T,Matrix.smul_apply,smul_eq_mul,gamma,amp]
  apply contDiff_const.mul
  apply ContDiff.sum
  intro k _
  exact (two_tensor _).mul (Complex.conjCLE.contDiff.comp (two_tensor _))

theorem two_n : ContDiff ℝ 2 N := by
  unfold N
  apply ContDiff.sum
  intro i _
  exact (contDiff_apply ℝ ℂ i).norm_sq ℂ

theorem two_level : ContDiff ℝ 2 level := by
  unfold level
  exact two_s.sub (contDiff_const.mul (two_n.pow 2))


theorem two_lag (x : Input) (k : ℝ) : ContDiff ℝ 2 (lag x k) := by
  have sm : ContDiff ℝ 2 energy := by
    unfold energy
    exact (contDiff_const.mul (two_w.add two_s)).sub (contDiff_const.mul (two_n.pow 2))
  unfold lag objective
  exact (sm.sub (contDiff_const.mul (two_n.pow 2))).sub (contDiff_const.mul two_level)

def Kform (x : Input) (k : ℝ) : Input →L[ℝ] Input →L[ℝ] ℝ :=
  (-(1:ℝ)/2) • fderiv ℝ (fderiv ℝ (lag x k)) x

theorem k_diag (x : Input) (k : ℝ) (u : Input) :
    Kform x k u u = -quadratic (lag x k) x u := by
  let f := lag x k
  have df : ContDiff ℝ 2 f := two_lag x k
  have sm : ContDiff ℝ 1 (fderiv ℝ f) := df.fderiv_right (by norm_num)
  have st (t : ℝ) : HasDerivAt (line x u) u t := by
    simpa only [real_line,one_smul] using ((hasDerivAt_id' t).smul_const u).const_add x
  have dd : deriv (fun r => f (line x u r)) = fun r => (fderiv ℝ f (line x u r)) u := by
    funext r
    exact (((df.differentiable (by norm_num) _).hasFDerivAt).comp_hasDerivAt r (st r)).deriv
  have a := (sm.differentiable le_rfl (line x u 0)).hasFDerivAt.comp_hasDerivAt 0 (st 0)
  have b := a.clm_apply (hasDerivAt_const (0:ℝ) u)
  have h := quadratic_deriv f (lag_smooth x k) x u (lag_quart x x u k)
  rw [dd] at h
  simp only [Function.comp_def,map_zero,add_zero,show line x u 0=x by simp [real_line]] at b
  change (-1/2:ℝ) * (fderiv ℝ (fderiv ℝ f) x u u) = _
  rw [b.unique h]
  unfold f
  ring

theorem k_symm (x : Input) (k : ℝ) (u v : Input) : Kform x k u v = Kform x k v u := by
  have a : IsSymmSndFDerivAt ℝ (lag x k) x := (two_lag x k).contDiffAt.isSymmSndFDerivAt (by norm_num)
  exact congrArg (fun y : ℝ => (-1/2:ℝ) * y) (a u v)

end FrameBudget
#check FrameBudget.two_tensor
#print axioms FrameBudget.two_tensor
#check FrameBudget.two_w
#print axioms FrameBudget.two_w
#check FrameBudget.two_s
#print axioms FrameBudget.two_s
#check FrameBudget.two_n
#print axioms FrameBudget.two_n
#check FrameBudget.two_level
#print axioms FrameBudget.two_level
#check FrameBudget.two_lag
#print axioms FrameBudget.two_lag
#check FrameBudget.k_diag
#print axioms FrameBudget.k_diag
#check FrameBudget.k_symm
#print axioms FrameBudget.k_symm
