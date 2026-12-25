import Connect.Bounds
import Mathlib.Analysis.Calculus.LagrangeMultipliers
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Calculus

/- Real smoothness is used throughout. Complex conjugation in the
   reduced density matrix is only real-linear. -/
noncomputable section
namespace Connect
open FieldHessian Orbit89 Paper16 Purity16
open scoped ComplexConjugate
set_option maxHeartbeats 6000000

theorem smooth_tensor (a : Four) : ContDiff ℝ 1 (fun x : Input => tensorX x a) := by
  unfold tensorX tensor
  apply ContDiff.div_const
  apply contDiff_const.mul
  change ContDiff ℝ 1 (fun x : Input =>
    if hs : (supp a).card = 4 then x (numbering.symm ⟨supp a,hs⟩) else 0)
  by_cases h : (supp a).card = 4
  · simp only [dif_pos h]
    exact contDiff_apply ℝ ℂ _
  · simp only [dif_neg h]
    exact contDiff_const

theorem smooth_w : ContDiff ℝ 1 W := by
  rw [show W = fun x => wedgeSq (tensorX x) from funext W_tensor]
  unfold wedgeSq
  apply ContDiff.div_const
  apply ContDiff.sum
  intro i _
  apply ContDiff.norm_sq ℂ
  unfold antisym Purity16.term copies
  apply ContDiff.sum
  intro j _
  exact contDiff_const.mul ((smooth_tensor _).mul (smooth_tensor _))

theorem smooth_s : ContDiff ℝ 1 S := by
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
  exact (smooth_tensor _).mul (Complex.conjCLE.contDiff.comp (smooth_tensor _))

theorem smooth_n : ContDiff ℝ 1 N := by
  unfold N
  apply ContDiff.sum
  intro i _
  exact (contDiff_apply ℝ ℂ i).norm_sq ℂ

theorem smooth_level : ContDiff ℝ 1 level := by
  unfold level
  exact smooth_s.sub (contDiff_const.mul (smooth_n.pow 2))

def objective (x y : Input) := energy y - energy x * (N y)^2

theorem smooth_objective (x : Input) : ContDiff ℝ 1 (objective x) := by
  have sm : ContDiff ℝ 1 energy := by
    unfold energy
    exact (contDiff_const.mul (smooth_w.add smooth_s)).sub (contDiff_const.mul (smooth_n.pow 2))
  unfold objective
  exact sm.sub (contDiff_const.mul (smooth_n.pow 2))

theorem line_derivative (x u : Input) : HasDerivAt (line x u) u 0 := by
  rw [show line x u = fun t : ℝ => x + t • u by funext t i; simp [line,Complex.real_smul]]
  simpa using (((hasDerivAt_id' (0:ℝ)).smul_const u).const_add x)

theorem directional_critical (f : Input → ℝ) (s : ContDiff ℝ 1 f) (x u : Input) :
    deriv (fun t => f (line x u t)) 0 = (fderiv ℝ f x) u := by
  have d : HasFDerivAt f (fderiv ℝ f x) (line x u 0) := by
    rw [show line x u 0 = x by funext i; simp [line]]
    exact (s.hasStrictFDerivAt (le_refl _)).hasFDerivAt
  exact (d.comp_hasDerivAt 0 (line_derivative x u)).deriv

end Connect
#check Connect.smooth_tensor
#print axioms Connect.smooth_tensor
#check Connect.smooth_w
#print axioms Connect.smooth_w
#check Connect.smooth_s
#print axioms Connect.smooth_s
#check Connect.smooth_n
#print axioms Connect.smooth_n
#check Connect.smooth_level
#print axioms Connect.smooth_level
#check Connect.smooth_objective
#print axioms Connect.smooth_objective
#check Connect.line_derivative
#print axioms Connect.line_derivative
#check Connect.directional_critical
#print axioms Connect.directional_critical
