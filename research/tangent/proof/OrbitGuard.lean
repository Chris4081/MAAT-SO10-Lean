import OrbitWindow

noncomputable section
namespace FrameBudget
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single Rest BasisF Finset LinearF Audit
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6500000
set_option maxRecDepth 4500

theorem quartic_test (a b c : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (test : ∀ r : ℝ, 0 ≤ a + r^2*b + r^4*c) :
    -b ≤ 2 * Real.sqrt (a*c) := by
  by_cases hb : 0 ≤ b
  · exact (neg_nonpos.mpr hb).trans (by positivity)
  have f (t : ℝ) (ht : 0 ≤ t) : 0 ≤ a+t*b+t^2*c := by
    have e := test (Real.sqrt t)
    rw [show (Real.sqrt t)^4=((Real.sqrt t)^2)^2 by ring,Real.sq_sqrt ht] at e
    exact e
  have neg := lt_of_not_ge hb
  rcases hc.eq_or_lt with z|pc
  · subst c
    have hn : 0 < -b := neg_pos.mpr neg
    have g := f ((a+1)/(-b)) (by positivity)
    rw [mul_zero,add_zero] at g
    rw [div_neg,neg_mul,div_mul_cancel₀ _ neg.ne] at g
    linarith
  have hn : 0 < -b := neg_pos.mpr neg
  have e := f ((-b)/(2*c)) (by positivity)
  field_simp at e
  have s := Real.sq_sqrt (mul_nonneg ha pc.le)
  nlinarith only [e,s,Real.sqrt_nonneg (a*c),neg]

def cost (x : Input) (k : ℝ) :=
  2*remJ k x + 2*Real.sqrt (remJ k x * width k)

theorem cost_better (x : Input) (k : ℝ) (h : k < 67/10) :
    0 ≤ cost x k ∧ cost x k < 3*J k x+capJ k := by
  have a := (window k h x).1
  obtain ⟨w,lt⟩ := width_ok k h
  have u : remJ k x ≤ J k x := by
    have t : 0 < 9-k := by linarith only [h]
    unfold remJ offset
    exact sub_le_self _ (by positivity)
  have root := Real.sq_sqrt (mul_nonneg a w.le)
  have m : 2*Real.sqrt (remJ k x * width k) ≤ remJ k x + width k := by
    nlinarith only [root,sq_nonneg (remJ k x - width k),a,w,Real.sqrt_nonneg (remJ k x * width k)]
  unfold cost
  exact ⟨by positivity,by linarith only [u,m,lt]⟩

theorem tight_guard (x z : Input) (k : ℝ) (n : N x = 1) (p : P₁ x = 7/54)
    (h : k < 67/10) (t : Audit.radial x z = 0) :
    -quadratic (lag x k) x z ≤ 2 * remJ k x * N z + 2*Real.sqrt (remJ k x * remJ k z) ∧
    -quadratic (lag x k) x z ≤ cost x k * N z := by
  have a := (window k h x).1
  obtain ⟨b,w⟩ := window k h z
  have e := quartic_test _ _ _ a b (even_shift x z k n p h t)
  have g := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left w a)
  have m : 0 ≤ N z := sum_nonneg fun _ _ => sq_nonneg _
  rw [← mul_assoc,Real.sqrt_mul' _ (sq_nonneg _),Real.sqrt_sq m] at g
  unfold cost
  constructor <;> linarith only [e,g]

end FrameBudget
#check FrameBudget.quartic_test
#print axioms FrameBudget.quartic_test
#check FrameBudget.cost_better
#print axioms FrameBudget.cost_better
#check FrameBudget.tight_guard
#print axioms FrameBudget.tight_guard
