import ProbeForm

noncomputable section
namespace PairProbe
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single Rest BasisF Finset LinearF Audit FrameBudget
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6500000
set_option maxRecDepth 4500

theorem euler (f : Input → ℝ) (s : ContDiff ℝ 1 f)
    (h : ∀ u (a : ℝ), f (a • u) = a^4 * f u) (y : Input) :
    fderiv ℝ f y y = 4 * f y := by
  have p := line_derivative y y
  have d := (s.differentiable le_rfl (line y y 0)).hasFDerivAt.comp_hasDerivAt 0 p
  have m (t : ℝ) : line y y t = (1+t) • y := by rw [real_line,add_smul,one_smul]
  have z : line y y 0 = y := by simp [real_line]
  rw [z,Function.comp_def] at d
  simp_rw [m,h] at d
  have b := (((hasDerivAt_id' (0:ℝ)).const_add (1:ℝ)).pow 4).mul_const (f y)
  simpa using d.unique b

theorem homogeneous (x : Input) (k : ℝ) (y : Input) (a : ℝ) :
    lag x k (a • y) = a^4 * lag x k y := by
  have nn : N (a • y) = a^2*N y := by
    have e : a • y = (a:ℂ) • y := by ext; simp [Complex.real_smul]
    rw [e];exact (scaling y a).1
  unfold lag objective
  rw [energy_smul,nn,radius_level_smul]
  ring

theorem null_radial (x : Input) (k : ℝ) (s : Slope x k) (v : Input) :
    Kform x k v x = 0 := by
  let f := lag x k
  have dv : fderiv ℝ f x v = 0 := lag_d x k s v
  have sm : ContDiff ℝ 1 (fderiv ℝ f) := (two_lag x k).fderiv_right (by norm_num)
  have a := (sm.differentiable le_rfl (line x v 0)).hasFDerivAt.comp_hasDerivAt 0 (line_derivative x v)
  have b := a.clm_apply (line_derivative x v)
  have z : line x v 0 = x := by simp [real_line]
  simp only [Function.comp_def,z,euler f (lag_smooth x k) (homogeneous x k)] at b
  have e := ((lag_smooth x k).differentiable le_rfl (line x v 0)).hasFDerivAt.comp_hasDerivAt 0
    (line_derivative x v)
  have t := e.const_mul (4:ℝ)
  rw [z,Function.comp_def] at t
  change (-1/2:ℝ) * (fderiv ℝ (fderiv ℝ f) x v x) = 0
  have u := b.unique t
  change _ + fderiv ℝ f x v = 4 * fderiv ℝ f x v at u
  linarith only [u,dv]

theorem remove_radius (x v : Input) (k a : ℝ) (s : Slope x k) :
    quadratic (lag x k) x (v - a • x) = quadratic (lag x k) x v := by
  apply neg_injective
  rw [←k_diag,←k_diag]
  simp only [map_sub,map_smul,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
    k_symm x k x v,null_radial x k s,smul_eq_mul,mul_zero,sub_zero]

theorem full_sign (x : Input) (k : ℝ) (n : N x = 1) (p : P₁ x = 7/54) (s : Slope x k) :
    TangentSign x k ↔ LevelSign x k := by
  refine ⟨?_,on_tangent x k⟩
  intro t w h
  have l : level x = 0 := by rw [level,S_purity,n,p];norm_num
  have b := euler level smooth_level radius_level_smul x
  rw [l,mul_zero] at b
  have a : fderiv ℝ N x x = 2 := by
    rw [radial_derivative,Audit.radial,real_line,one_smul,←norm_emb,map_add,norm_add_sq_real,
      real_inner_self_eq_norm_sq,norm_emb,n];norm_num
  let r := fderiv ℝ N x w / 2
  rw [←remove_radius x w k r s]
  apply t
  rw [mem_tan,←radial_derivative,normalResponse,directional_critical level smooth_level]
  rw [normalResponse,directional_critical level smooth_level] at h
  rw [map_sub,map_smul,a,map_sub,map_smul,b,h,smul_eq_mul,smul_zero,sub_zero]
  unfold r
  exact ⟨by ring,rfl⟩

end PairProbe
#check PairProbe.euler
#print axioms PairProbe.euler
#check PairProbe.homogeneous
#print axioms PairProbe.homogeneous
#check PairProbe.null_radial
#print axioms PairProbe.null_radial
#check PairProbe.remove_radius
#print axioms PairProbe.remove_radius
#check PairProbe.full_sign
#print axioms PairProbe.full_sign
