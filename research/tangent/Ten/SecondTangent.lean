import Ten.SecondQuart

/- Exact constrained second variation. A transverse perturbation of
   order r² solves the equation level=0 by the intermediate value theorem.
   The homogeneous objective removes the separate radial constraint. -/
noncomputable section
namespace Ten
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect
set_option maxHeartbeats 6700000

def Maximal (x : Input) : Prop :=
  ∀ y : Input, N y = 1 → P₁ y = 7/54 → P₂ y ≤ P₂ x

theorem transverse (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (mx : Maximal x) : ∃ v : Input, fderiv ℝ level x v = 1 := by
  have lo := mx starState star_data.1.1 star_data.1.2.1
  obtain ⟨v,d⟩ := nonsingular x n p (by linarith only [lo,star_data.2])
  unfold normalResponse at d
  rw [directional_critical level smooth_level] at d
  refine ⟨(fderiv ℝ level x v)⁻¹ • v,?_⟩
  rw [map_smul,smul_eq_mul,inv_mul_cancel₀ d]

theorem lag_zero (x : Input) (n : N x = 1) (p : P₁ x = 7/54) (k : ℝ) :
    lag x k x = 0 := by
  rw [lag,objective,n,(fixed_energy x n p).2]
  ring

theorem tangent_second (x : Input) (n : N x = 1) (p : P₁ x = 7/54) (mx : Maximal x)
    (k : ℝ) (s : Slope x k) (u : Input) (tan : normalResponse x u = 0) :
    quadratic (lag x k) x u ≤ 0 := by
  by_contra! pos
  obtain ⟨v,dv⟩ := transverse x n p mx
  unfold normalResponse at tan
  rw [directional_critical level smooth_level] at tan
  let C (z : ℝ × ℝ) := z.2 + tailQ level x (u + (z.1*z.2) • v) z.1
  let G (z : ℝ × ℝ) := tailQ (lag x k) x (u + (z.1*z.2) • v) z.1
  have c : Continuous C := continuous_snd.add (tailQ_cont level smooth_level x u v)
  have g : Continuous G := tailQ_cont _ (lag_smooth x k) x u v
  obtain ⟨r,a,pr,zc,pg⟩ := corrected_positive C G c g (-(quadratic level x u))
    (by intro a; simp [C,tailQ]) (by simpa [G,tailQ] using pos)
  let w := u + (r*a) • v
  have levelZero : level (line x w r) = 0 := by
    rw [tailQ_eq _ smooth_level x w (quartics x w).2, (fixed_energy x n p).2]
    have dw : fderiv ℝ level x w = r*a := by
      unfold w
      rw [map_add,map_smul,tan,dv,smul_eq_mul,mul_one,zero_add]
    change a + tailQ level x w r = 0 at zc
    rw [dw]
    linarith only [congrArg (fun z => r^2*z) zc]
  have gt : 0 < lag x k (line x w r) := by
    rw [tailQ_eq _ (lag_smooth x k) x w (lag_quart x x w k),
      lag_zero x n p,lag_d x k s,mul_zero,zero_add,zero_add]
    exact mul_pos (sq_pos_of_pos pr) pg
  unfold lag objective at gt
  rw [levelZero,mul_zero,sub_zero] at gt
  exact (not_lt_of_ge (at_level x n p mx _ levelZero)) (sub_pos.mp gt)

def twoDirection (x : Input) (i j : Orb) (a b : ℝ) :=
  a • axisDir x i + b • axisDir x j

theorem two_tangent (x : Input) (n : N x = 1) (p : P₁ x = 7/54) (dg : Diag x)
    (i j : Orb) (a b : ℝ) (tan : a*h x i + b*h x j = 0) :
    normalResponse x (twoDirection x i j a b) = 0 := by
  have di := (axisVariation x n p dg i).2
  have dj := (axisVariation x n p dg j).2
  unfold normalResponse at di dj ⊢
  rw [directional_critical _ smooth_level] at di dj ⊢
  rw [twoDirection,map_add,map_smul,map_smul,di,dj,smul_eq_mul,smul_eq_mul]
  linarith only [tan]

theorem two_second (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (mx : Maximal x) (dg : Diag x) (k : ℝ) (s : Slope x k)
    (i j : Orb) (a b : ℝ) (tan : a*h x i + b*h x j = 0) :
    deriv (deriv (fun r => lag x k (line x (twoDirection x i j a b) r))) 0 ≤ 0 := by
  rw [(quadratic_deriv _ (lag_smooth x k) x _ (lag_quart x x _ k)).deriv]
  exact mul_nonpos_of_nonneg_of_nonpos (by norm_num)
    (tangent_second x n p mx k s _ (two_tangent x n p dg i j a b tan))

end Ten
#check Ten.transverse
#print axioms Ten.transverse
#check Ten.lag_zero
#print axioms Ten.lag_zero
#check Ten.tangent_second
#print axioms Ten.tangent_second
#check Ten.two_tangent
#print axioms Ten.two_tangent
#check Ten.two_second
#print axioms Ten.two_second
