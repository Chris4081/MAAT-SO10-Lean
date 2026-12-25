import JointHessian

noncomputable section
namespace FrameBudget
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single Rest BasisF Finset LinearF Audit
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6500000
set_option maxRecDepth 4500

/-- Retain the joint affine information before taking any separate suprema. -/
theorem affine_scaled (x : Input) :
    8/5 * N x ^ 2 ≤ S x ∧ W x ≤ 3 * N x ^ 2 - 3/4 * S x := by
  rcases (show 0 ≤ N x from sum_nonneg fun _ _ => sq_nonneg _).eq_or_lt with z|p
  · have s := S_safe.2 x
    have w := W_safe.2 x
    rw [← z] at s w ⊢
    constructor <;> linarith only [s,w]
  let r := (Real.sqrt (N x))⁻¹
  have m : r^2*N x = 1 := by unfold r;rw [inv_pow,Real.sq_sqrt p.le,inv_mul_cancel₀ p.ne']
  have k : r^4*N x^2 = 1 := by rw [show r^4=(r^2)^2 by ring,← mul_pow,m];ring
  let y := (r:ℂ) • x
  obtain ⟨nm,ss,ww⟩ := scaling x r
  have n : N y = 1 := nm.trans m
  have lo := (Connect.norm_range y n).1
  have a := CPair.affine y n
  have e : W y = 2-32*P₁ y+36*P₂ y := Paper16.identity y n
  constructor
  · apply le_of_mul_le_mul_left _ (show 0 < r^4 by unfold r; positivity)
    linarith only [lo,ss,k]
  apply le_of_mul_le_mul_left _ (show 0 < r^4 by unfold r; positivity)
  linarith only [a,e,ww,k,ss,S_purity y]

def offset (k : ℝ) := (9-k)*(8/5)
def width (k : ℝ) := if k ≤ 9/4 then (9-k)*(12/5) else 81/5
def remJ (k : ℝ) (x : Input) := J k x - offset k * N x ^ 2

theorem window (k : ℝ) (h : k < 67/10) (x : Input) :
    0 ≤ remJ k x ∧ remJ k x ≤ width k * N x ^ 2 := by
  have a : 0 ≤ 9-k := by linarith only [h]
  obtain ⟨lo,hi⟩ := affine_scaled x
  unfold remJ J offset width
  constructor
  · linarith only [(W_safe.2 x).1,mul_le_mul_of_nonneg_left lo a]
  split
  next b => linarith only [hi,mul_le_mul_of_nonneg_left (S_safe.2 x).2 (sub_nonneg.mpr b)]
  next b => linarith only [hi,mul_le_mul_of_nonneg_left lo (sub_nonneg.mpr (le_of_not_ge b))]

theorem width_ok (k : ℝ) (h : k < 67/10) :
    0 < width k ∧ width k < capJ k := by
  unfold width capJ
  split <;> constructor <;> linarith

theorem even_shift (x z : Input) (k : ℝ) (n : N x = 1) (p : P₁ x = 7/54)
    (h : k < 67/10) (t : Audit.radial x z = 0) (r : ℝ) :
    0 ≤ remJ k x + r^2*(quadratic (lag x k) x z+2*remJ k x*N z)+r^4*remJ k z := by
  have e (a : ℝ) := tailQ_eq _ (lag_smooth x k) x z (lag_quart x x z k) a
  have b (a : ℝ) : 0 ≤ lag x k (line x z a) + remJ k x * (1+a^2*N z)^2 := by
    have q : N (line x z a) = 1+a^2*N z := by
      unfold Audit.radial at t
      rw [n_line x z a,t,mul_zero,add_zero,n]
    rw [split_lag _ n p,←q,remJ,n]
    linarith only [show 0 ≤ J k (line x z a) - offset k * N (line x z a)^2 from (window k h _).1]
  have u := add_nonneg (b r) (b (-r))
  rw [e r,e (-r)] at u
  have f : lag x k x = 0 := by rw [split_lag _ n p,n];ring
  unfold tailQ at u
  rw [f,split_lag x n p k z] at u
  unfold remJ at u ⊢
  rw [n] at u ⊢
  linarith only [u]

end FrameBudget
#check FrameBudget.affine_scaled
#print axioms FrameBudget.affine_scaled
#check FrameBudget.window
#print axioms FrameBudget.window
#check FrameBudget.width_ok
#print axioms FrameBudget.width_ok
#check FrameBudget.even_shift
#print axioms FrameBudget.even_shift
