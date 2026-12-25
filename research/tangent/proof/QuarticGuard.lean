import OrbitNull
noncomputable section
namespace Audit
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single Rest BasisF Finset LinearF
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6500000
set_option maxRecDepth 3500


/-- Positive homogeneous part of the constrained Lagrangian. -/
def J (k : ℝ) (x : Input) : ℝ := 9*W x+(9-k)*S x
def capJ (k : ℝ) := 81/5+4*(9-k)
def radial (x z : Input) := N (line x z 1)-N x-N z

theorem positiveJ (k : ℝ) (h : k < 67/10) (x : Input) :
    0 ≤ J k x ∧ J k x ≤ capJ k*N x^2 := by
  have a : 0 ≤ 9-k := by linarith only [h]
  unfold J capJ
  exact ⟨add_nonneg (mul_nonneg (by norm_num) (W_safe.2 x).1)
    (mul_nonneg a (S_safe.2 x).1), by
    linarith only [LinearF.envelope x, mul_le_mul_of_nonneg_left (S_safe.2 x).2 a]⟩

theorem split_lag (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (k : ℝ) (u : Input) : lag x k u = J k u - J k x * N u^2 := by
  unfold lag objective level energy J
  rw [n,S_purity,S_purity,p]
  ring

theorem even_line (x z : Input) (k : ℝ) (n : N x = 1) (p : P₁ x = 7/54)
    (h : k < 67/10) (r : ℝ) :
    0 ≤ J k x + r^2*(quadratic (lag x k) x z+J k x*(2*N z+(radial x z)^2))+
      r^4*J k z := by
  have e (a : ℝ) := tailQ_eq _ (lag_smooth x k) x z (lag_quart x x z k) a
  have b (a : ℝ) : 0 ≤ lag x k (line x z a) + J k x * (1+a*radial x z+a^2*N z)^2 := by
    have q : N (line x z a) = 1+a*radial x z+a^2*N z := by
      unfold radial
      rw [n_line x z a,n]
    rw [split_lag x n p,←q,sub_add_cancel]
    exact (positiveJ k h _).1
  have t := add_nonneg (b r) (b (-r))
  rw [e r,e (-r)] at t
  have f : lag x k x = 0 := by rw [split_lag _ n p,n];ring
  unfold tailQ at t
  rw [f,split_lag x n p k z] at t
  linarith only [t]

theorem guard_q (x z : Input) (k : ℝ) (n : N x = 1) (p : P₁ x = 7/54)
    (h : k < 67/10) :
    -quadratic (lag x k) x z ≤ (3*J k x+capJ k)*N z + J k x*(radial x z)^2 := by
  rcases (show 0 ≤ N z from sum_nonneg fun _ _ => sq_nonneg _).eq_or_lt with e|e
  · have zz : z = 0 := by
      funext i
      have q := single_le_sum (f:=fun i => ‖z i‖^2) (fun _ _ => sq_nonneg _) (mem_univ i)
      change ‖z i‖^2 ≤ N z at q
      rw [←e] at q
      simpa using (show ‖z i‖ = 0 by nlinarith only [q])
    subst z
    have j0 : J k 0 = 0 := by
      have t := positiveJ k h 0
      rw [←e] at t
      linarith only [t]
    have f : lag x k 0 = 0 := by rw [split_lag _ n p,j0,←e];ring
    unfold quadratic radial
    simp only [real_line,smul_zero,add_zero,←e,f]
    linarith
  let r := (Real.sqrt (N z))⁻¹
  have a : r^2*N z = 1 := by unfold r;rw [inv_pow,Real.sq_sqrt e.le,inv_mul_cancel₀ e.ne']
  have b : r^4*N z^2 = 1 := by rw [show r^4=(r^2)^2 by ring,←mul_pow,a];ring
  have g := even_line x z k n p h r
  have j := mul_le_mul_of_nonneg_left (positiveJ k h z).2 (show 0 ≤ r^4 by positivity)
  have f : r^4*(capJ k*N z^2) = capJ k := by rw [mul_left_comm,b,mul_one]
  rw [f] at j
  apply le_of_mul_le_mul_left _ (show 0 < r^2 by unfold r;positivity)
  linarith only [g,j,congrArg (fun u => J k x * u) a,congrArg (fun u => capJ k * u) a]

end Audit
#check Audit.positiveJ
#print axioms Audit.positiveJ
#check Audit.split_lag
#print axioms Audit.split_lag
#check Audit.even_line
#print axioms Audit.even_line
#check Audit.guard_q
#print axioms Audit.guard_q
