import Ten.SecondSupport

/- A test on the actual maximizing field, with the same multiplier for
   both orbitals and all tangent weights. The test only uses the diagonal
   lower bound after deformation, not an assumed diagonal deformed frame. -/
noncomputable section
namespace Ten
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Filter
open scoped Topology
set_option maxHeartbeats 8500000

def pairCurvature (x : Input) (k : ℝ) (i j : Orb) (a b : ℝ) :=
  a*b*mixedCost x k i j +
    (9-k)*(∑ l, (a*joint x i l+b*joint x j l)^2) -
    penalty x k*(a*t x i+b*t x j)^2

theorem pair_scale (x : Input) (k : ℝ) (i j : Orb) (a b : ℝ) :
    productTest x k i j a b 0 = 4*pairCurvature x k i j a b := by
  have term (l : Orb) :
      (2*a*joint x i l+2*b*joint x j l)^2 = 4*(a*joint x i l+b*joint x j l)^2 := by ring
  simp only [productTest,pairCurvature,ratio,zero_mul,add_zero,term,← Finset.mul_sum]
  ring

theorem compare_curves (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (k : ℝ) (s : Slope x k) (u v : Input)
    (F : ℝ → ℝ) (cont : Continuous F)
    (low : ∀ r : ℝ, r^2*F r ≤ lag x k (line x (u+r • v) r)) :
    F 0 ≤ quadratic (lag x k) x u := by
  let G (r : ℝ) := tailQ (lag x k) x (u+r • v) r
  have cg : Continuous G := by
    have d := (tailQ_cont _ (lag_smooth x k) x u v).comp
      (continuous_id.prodMk (continuous_const (y:=(1:ℝ))))
    simpa only [Function.comp_def,id_eq,mul_one] using d
  have step : F ≤ᶠ[𝓝[>] (0:ℝ)] G := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    change 0 < r at hr
    have z := low r
    rw [tailQ_eq _ (lag_smooth x k) x _ (lag_quart x x _ k),
      lag_zero x n p,lag_d x k s,mul_zero,zero_add,zero_add] at z
    exact le_of_mul_le_mul_left z (sq_pos_of_pos hr)
  have lim : F 0 ≤ G 0 :=
    le_of_tendsto_of_tendsto cont.continuousWithinAt cg.continuousWithinAt step
  simpa [G,tailQ] using lim

theorem lower_curvature (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (k : ℝ) (s : Slope x k) (lt : k < 9)
    (i j : Orb) (a b : ℝ) :
    4*pairCurvature x k i j a b ≤ quadratic (lag x k) x (twoDirection x i j a b) := by
  rw [← pair_scale]
  apply compare_curves x n p k s _ (pairDir x i j a b) _ (productTest_cont x k i j a b)
  intro r
  rw [← product_line]
  exact scaled_support x n p dg k (of_slope x n p dg k s) lt i j a b r

theorem pair_test (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (mx : Maximal x) (dg : Diag x) (k : ℝ) (s : Slope x k)
    (i j : Orb) (a b : ℝ) (tan : a*h x i + b*h x j = 0) :
    pairCurvature x k i j a b ≤ 0 := by
  have lo := mx starState star_data.1.1 star_data.1.2.1
  have lt := price_cap x n p (by linarith only [lo,star_data.2]) k s
  linarith only [lower_curvature x n p dg k s lt i j a b,
    tangent_second x n p mx k s _ (two_tangent x n p dg i j a b tan)]

theorem pair_test_all (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (mx : Maximal x) (k : ℝ) (s : Slope x k)
    (U : Matrix10) (hu : Unitary16.Unitary U) (dg : Diag (Cut16.move U x)) :
    let y := Cut16.move U x
    ∀ (i j : Orb) (a b : ℝ), a*h y i + b*h y j = 0 → pairCurvature y k i j a b ≤ 0 := by
  have my : Maximal (Cut16.move U x) := by
    intro z nz pz
    rw [(Cut16.unchanged U hu _).2]
    exact mx z nz pz
  exact pair_test _ ((Cut16.norm_preserved U hu _).trans n)
    ((Cut16.unchanged U hu _).1.trans p) my dg k (multiplierMove U hu x k s)

end Ten
#check Ten.pair_scale
#print axioms Ten.pair_scale
#check Ten.compare_curves
#print axioms Ten.compare_curves
#check Ten.lower_curvature
#print axioms Ten.lower_curvature
#check Ten.pair_test
#print axioms Ten.pair_test
#check Ten.pair_test_all
#print axioms Ten.pair_test_all
