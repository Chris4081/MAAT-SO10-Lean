import TiltOff

noncomputable section
namespace PairProbe
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Fock16 Connect Ten Finset FrameBudget
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6500000
set_option maxRecDepth 4500

open Filter
open scoped Topology
theorem diag_product (x : Input) (dg : Diag x) (i j : Orb) (u v : ℝ) :
    let c := strength u
    let d := strength v
    56/27 + 2*(c*(h x i + (56/27)*t x i) + d*(h x j + (56/27)*t x j)
      + c*d*triCharge x i j) + (∑ l, (occShift x i j c d l)^2) =
        ∑ l, t (crossDil x i j u v) l ^ 2 := by
  dsimp only
  unfold Diag at dg
  rw [← corr_h,← corr_h]
  conv_lhs => lhs; lhs;rw [← dg]
  unfold triCharge
  simp only [mul_sum,←sum_add_distrib]
  exact sum_congr rfl fun l _ => by rw [product_t,occShift];ring

theorem product_exact (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (k : ℝ) (e : Eqns x k) (i j : Orb) (a b r : ℝ) :
    let u := twoDirection x i j a b
    let v := pairDir x i j a b
    lag x k (line x (u+r • v) r) =
      r^2*(productTest x k i j a b r + (9-k)*lost x (u+r • v) r) := by
  intro u v
  have eq : line x (u+r • v) r = crossDil x i j (r*a) (r*b) := (product_line _ _ _ _ _ _).symm
  rw [lag_form x n p,off_split _ _ p dg,eq,← diag_product x dg,product_w,product_n,n]
  let c := strength (r*a)
  let d := strength (r*b)
  have f : r^2*productTest x k i j a b r =
      c*d*mixedCost x k i j + (9-k)*(∑ l, (occShift x i j c d l)^2) -
      penalty x k*(normShift x i j c d)^2 := by
    have q (z : ℝ) : strength (r*z) = r*ratio z r := by unfold strength ratio;ring
    have g (l : Orb) : occShift x i j c d l =
        r*(ratio a r*joint x i l + ratio b r*joint x j l + r*ratio a r*ratio b r*tri x i j l) := by
      rw [occShift,show c = _ from q a,show d = _ from q b];ring
    simp only [g,mul_pow,←mul_sum]
    rw [normShift,show c = _ from q a,show d = _ from q b]
    unfold productTest
    ring
  rw [mul_add (r^2),f]
  unfold c d mixedCost penalty normShift
  linarith only [congrArg (fun z => 2*strength (r*a)*z) (e i),
    congrArg (fun z => 2*strength (r*b)*z) (e j)]

theorem pair_exact (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (k : ℝ) (s : Slope x k) (i j : Orb) (a b : ℝ) :
    let u := twoDirection x i j a b
    Kform x k u u + (9-k)*lost x u 0 = -4*pairCurvature x k i j a b := by
  intro u
  let v := pairDir x i j a b
  let f (r : ℝ) := productTest x k i j a b r + (9-k)*lost x (u+r • v) r
  let g (r : ℝ) := tailQ (lag x k) x (u+r • v) r
  have cf : Continuous f := (productTest_cont _ _ _ _ _ _).add (continuous_const.mul (lost_cont _ _ _))
  have cg : Continuous g := by
    have d := (tailQ_cont _ (lag_smooth x k) x u v).comp
      (continuous_id.prodMk (continuous_const (y:=(1:ℝ))))
    simpa only [Function.comp_def,id_eq,mul_one] using d
  have eq : f =ᶠ[𝓝[>] (0:ℝ)] g := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    change 0 < r at hr
    have z : lag x k (line x (u+r • v) r) = r^2*f r :=
      product_exact x n p dg k (of_slope x n p dg k s) i j a b r
    rw [tailQ_eq _ (lag_smooth x k) x _ (lag_quart x x _ k),
        lag_zero x n p,lag_d x k s,mul_zero,zero_add,zero_add] at z
    exact mul_left_cancel₀ (sq_pos_of_pos hr).ne' z.symm
  have q : f 0 = g 0 := tendsto_nhds_unique_of_eventuallyEq cf.continuousWithinAt cg.continuousWithinAt eq
  simp only [f,g,zero_smul,add_zero,tailQ,zero_mul,zero_pow,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,pair_scale] at q
  rw [k_diag]
  linarith only [q]

end PairProbe
#check PairProbe.diag_product
#print axioms PairProbe.diag_product
#check PairProbe.product_exact
#print axioms PairProbe.product_exact
#check PairProbe.pair_exact
#print axioms PairProbe.pair_exact
