import Ten.SecondDilation

/- For a maximizing field the coefficient 9-k is positive, so replacing
   the perturbed one-body purity by diagonal squares gives a lower
   support to the Lagrangian. We retain mixed triple occupations. -/
noncomputable section
namespace Ten
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect
set_option maxHeartbeats 8200000

def penalty (x : Input) (k : ℝ) := 9*W x+(9-k)*(56/27)

def mixedCost (x : Input) (k : ℝ) (i j : Orb) :=
  9*CPair.shared (load x) j i + 2*(9-k)*triCharge x i j - 2*penalty x k*joint x i j

theorem lag_form (x : Input) (n : N x = 1) (p : P₁ x = 7/54) (k : ℝ) (y : Input) :
    lag x k y = 9*W y + (9-k)*S y - penalty x k * N y^2 := by
  have sx : S x = 56/27 := by rw [S_purity,p]; norm_num
  unfold lag objective level energy penalty
  rw [n,sx]
  ring

theorem product_support (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (k : ℝ) (e : Eqns x k) (lt : k < 9) (i j : Orb) (u v : ℝ) :
    let c := strength u
    let d := strength v
    c*d*mixedCost x k i j + (9-k)*(∑ l, (occShift x i j c d l)^2) -
      penalty x k*(normShift x i j c d)^2 ≤ lag x k (crossDil x i j u v) := by
  dsimp only
  rw [lag_form x n p,product_w,product_n,n]
  refine le_trans ?_ (sub_le_sub (add_le_add le_rfl (mul_le_mul_of_nonneg_left (product_s x dg i j u v) (sub_nonneg.mpr lt.le))) le_rfl)
  unfold mixedCost penalty normShift
  linarith only [congrArg (fun z => 2*strength u*z) (e i),
    congrArg (fun z => 2*strength v*z) (e j)]

def ratio (a r : ℝ) := 2*a + r*a^2

def productTest (x : Input) (k : ℝ) (i j : Orb) (a b r : ℝ) :=
  let c := ratio a r
  let d := ratio b r
  c*d*mixedCost x k i j +
    (9-k)*(∑ l, (c*joint x i l + d*joint x j l + r*c*d*tri x i j l)^2) -
    penalty x k*(c*t x i + d*t x j + r*c*d*joint x i j)^2

theorem productTest_cont (x : Input) (k : ℝ) (i j : Orb) (a b : ℝ) :
    Continuous (productTest x k i j a b) := by
  unfold productTest ratio
  fun_prop

theorem scaled_support (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (k : ℝ) (e : Eqns x k) (lt : k < 9) (i j : Orb) (a b r : ℝ) :
    r^2 * productTest x k i j a b r ≤ lag x k (crossDil x i j (r*a) (r*b)) := by
  have c (z : ℝ) : strength (r*z) = r*ratio z r := by unfold strength ratio; ring
  have w (l : Orb) :
      occShift x i j (strength (r*a)) (strength (r*b)) l =
        r*(ratio a r*joint x i l + ratio b r*joint x j l +
          r*ratio a r*ratio b r*tri x i j l) := by
    rw [occShift,c,c]; ring
  apply le_trans _ (product_support x n p dg k e lt i j (r*a) (r*b))
  dsimp only [productTest]
  simp only [w,mul_pow,← Finset.mul_sum]
  rw [normShift,c,c]
  exact le_of_eq (by ring)

end Ten
#check Ten.lag_form
#print axioms Ten.lag_form
#check Ten.product_support
#print axioms Ten.product_support
#check Ten.productTest_cont
#print axioms Ten.productTest_cont
#check Ten.scaled_support
#print axioms Ten.scaled_support
