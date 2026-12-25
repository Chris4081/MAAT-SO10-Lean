import OrbitTiles

noncomputable section
namespace FrameBudget
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single Rest BasisF Finset LinearF Audit
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6500000
set_option maxRecDepth 4500

theorem line_entry (x a : Input) (i : Ix) :
    HasDerivAt (fun t => line x a t i) (a i) 0 := by
  simpa only [real_line,Pi.add_apply,Pi.smul_apply,one_smul] using
    ((hasDerivAt_id' (0:ℝ)).smul_const (a i)).const_add (x i)

theorem weight_diff (x a : Input) (i : Ix) :
    HasDerivAt (fun t => nb (line x a t) (line x a t) i) (2*nb x a i) 0 := by
  unfold nb
  rw [mul_sum]
  apply HasDerivAt.fun_sum
  intro j _
  have g := ((line_entry x a j).norm_sq).const_mul (edge i j)
  simp only [real_line,zero_smul,add_zero] at g
  simp only [real_inner_self_eq_norm_sq,real_line]
  rw [show 2 * (edge i j * ⟪x j, a j⟫_ℝ) = edge i j * (2 * ⟪x j, a j⟫_ℝ) by ring]
  exact g

theorem quad_diff (x a v b : Input) :
    HasDerivAt (fun t => quad (line x a t) (line x a t) (line x a t) (line v b t))
      (2*quad x a x v + quad x x x b + quad x x a v) 0 := by
  unfold quad
  rw [mul_sum,←sum_add_distrib,←sum_add_distrib]
  apply HasDerivAt.fun_sum
  intro i _
  have e := (weight_diff x a i).mul ((line_entry x a i).inner ℝ (line_entry v b i))
  have z (y u : Input) : line y u 0 = y := by simp [real_line]
  simp only [z] at e
  convert e using 1
  ring

theorem df_mass (x u : Input) : fderiv ℝ oneMass x u = 4 * quad x x x u := by
  rw [← directional_critical oneMass (mass_smooth.of_le (by norm_num)) x u]
  have h := quad_diff x u x u
  have eq : (fun t => oneMass (line x u t)) =
      (fun t => quad (line x u t) (line x u t) (line x u t) (line x u t)) := funext fun _ => mass_quad _
  rw [eq,h.deriv,swap_pairs x u x x,swap_last x x u x]
  ring

end FrameBudget
#check FrameBudget.line_entry
#print axioms FrameBudget.line_entry
#check FrameBudget.weight_diff
#print axioms FrameBudget.weight_diff
#check FrameBudget.quad_diff
#print axioms FrameBudget.quad_diff
#check FrameBudget.df_mass
#print axioms FrameBudget.df_mass
