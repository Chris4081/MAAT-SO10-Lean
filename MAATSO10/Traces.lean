import MAATSO10.Jets
import MAATSO10.Coordinates
noncomputable section
namespace MAAT
open Matrix
open scoped Matrix
abbrev Mat := Matrix PairIx PairIx ℝ
def op (X : Four) : Mat := Matrix.of (Q X)

theorem op_add (X Y : Four) : op (X+Y) = op X + op Y := by
  ext i j
  simp only [op,Matrix.of_apply,Matrix.add_apply,Q,e,pick]
  split <;> simp [mul_add]
theorem op_scale (r : ℝ) (X : Four) : op (r • X) = r • op X := by
  ext i j
  simp only [op,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,Q_scale]

theorem op_sym (X : Four) (i j : PairIx) : op X i j = op X j i := Q_symm X i j

theorem op_sq (X : Four) (i j : PairIx) : (op X * op X) i j = gram (Q X) i j := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [op_sym X k j]; rfl

theorem trace₂ (X : Four) : (op X * op X).trace = 24 * N X := by
  simp only [Matrix.trace, Matrix.diag_apply, op_sq, gram, N, sqNorm, pow_two]
  ring

theorem trace₃ (X : Four) : (op X * op X * op X).trace = 8 * C X := by
  unfold C
  rw [mul_div_cancel₀ _ (by norm_num : (8:ℝ) ≠ 0)]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (op X * op X * op X) i i = _
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [op_sq,op_sym X j i]; rfl

theorem trace₄ (X : Four) : ((op X * op X) * (op X * op X)).trace = 16 * tr4 X := by
  unfold tr4
  rw [mul_div_cancel₀ _ (by norm_num : (16:ℝ) ≠ 0)]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ((op X * op X) * (op X * op X)) i i = _
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [op_sq,op_sq, pow_two]
  congr 1
  unfold gram; simp only [mul_comm]

theorem cubicTaylor (X Y : Four) (t : ℝ) :
    C (X+t • Y) = C X + t * (3/8 * (op X * op X * op Y).trace)
       + t^2 * (3/8 * (op Y * op Y * op X).trace) + t^3 * C Y := by
  have eq := trace₃ (X+t • Y)
  rw [op_add,op_scale] at eq
  simp only [add_mul,mul_add,Matrix.mul_smul,Matrix.smul_mul,Matrix.trace_add,
    Matrix.trace_smul,smul_eq_mul,trace₃] at eq
  linarith only [eq, congrArg (fun z : ℝ => t*z) (Matrix.trace_mul_cycle (op X) (op X) (op Y)),
    congrArg (fun z : ℝ => t*z) (Matrix.trace_mul_cycle (op Y) (op X) (op X)),
    congrArg (fun z : ℝ => t^2*z) (Matrix.trace_mul_cycle (op Y) (op Y) (op X)),
    congrArg (fun z : ℝ => t^2*z) (Matrix.trace_mul_cycle (op X) (op Y) (op Y))]

theorem cubic_derivative (X Y : Four) :
    fderiv ℝ C X Y = 3/8 * (op X * op X * op Y).trace := by
  have hx : HasDerivAt (fun t : ℝ => X+t • Y) Y 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const Y).const_add X
  have hd : HasFDerivAt C (fderiv ℝ C X) (X+(0:ℝ) • Y) := by
    simpa using ((smoothC 1).differentiable (by norm_num) X).hasFDerivAt
  have d := hd.comp_hasDerivAt (0:ℝ) hx
  simp only [Function.comp_def, cubicTaylor] at d
  apply d.unique
  have u := hasDerivAt_id' (0:ℝ)
  simpa using ((((u.mul_const (3/8 * (op X * op X * op Y).trace)).const_add (C X)).add
    ((u.pow 2).mul_const (3/8 * (op Y * op Y * op X).trace))).add ((u.pow 3).mul_const (C Y)))

end MAAT
