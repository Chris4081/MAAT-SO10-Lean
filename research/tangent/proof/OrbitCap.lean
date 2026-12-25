import OrbitCertificate

noncomputable section
namespace FrameBudget
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single Rest BasisF Finset LinearF Audit
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6500000
set_option maxRecDepth 4500

theorem price_limit (x : Input) (k : ℝ) (s : Survivor x k) :
    0 < cost x k ∧ cost x k < 76.77 := by
  obtain ⟨⟨n,p,high,up,kl,ku,_⟩,_⟩ := s
  have a : remJ k x = (972*P₂ x-58)/3 + (9-k)*64/135 := by
    have e : 972*P₂ x = 58+27*W x := Attack91.score x n p
    unfold remJ J offset
    rw [n,S_purity,p]
    linarith only [e]
  have pos : 0 < remJ k x := by linarith only [a,ku,high]
  have a1 : remJ k x < 16.57127 := by linarith only [a,up,kl]
  have a2 : width k < 28.71404 := by unfold width;split <;> linarith only [kl]
  have prod := mul_lt_mul_of_pos_left a2 pos
  have w := (width_ok k ku).1
  have e := Real.sq_sqrt (mul_nonneg pos.le w.le)
  have f : Real.sqrt (remJ k x * width k) < 21.8137 := by
    nlinarith only [a1,prod,e]
  unfold cost
  exact ⟨by positivity,by linarith only [a1,f]⟩

/-- The upper half is a consistency check even without the maximum's second-order sign. -/
theorem upper_without_max (x : Input) (k : ℝ) (n : N x = 1) (p : P₁ x = 7/54)
    (ku : k < 67/10) (st : Slope x k) (w : Input) (r : Audit.radial x w = 0)
    (d : Params) : -quadratic (lag x k) x w ≤ cost x k * N (w - vel x d) := by
  have z : Audit.radial x (w - vel x d) = 0 := by
    have v := ((mem_tan x _).mp (vel_tan x d)).1
    rw [←radial_derivative,map_sub,radial_derivative,radial_derivative,r,v,sub_zero]
  have a : quadratic (lag x k) x (w - vel x d) = quadratic (lag x k) x w := by
    simpa only [neg_smul,one_smul,sub_eq_add_neg] using null_orbit x k st d w (-1)
  rw [← a]
  exact (tight_guard x _ k n p ku z).2

theorem off_max (x : Input) (k : ℝ) (n : N x = 1) (p : P₁ x = 7/54)
    (ku : k < 67/10) (st : Slope x k) (D : Params →ₗ[ℝ] Params) :
    (cost x k • gram (residual x D) - curvature x k).PosSemidef := by
  constructor
  · apply Matrix.IsHermitian.ext
    intro i j
    simp only [star_trivial,Matrix.sub_apply,Matrix.smul_apply]
    have a := congrArg (fun M : Sq => M i j) (gram_pos (residual x D)).1.eq
    simp only [Matrix.conjTranspose_apply,star_trivial] at a
    rw [a,curvature,Matrix.of_apply,Matrix.of_apply,k_symm]
  intro a
  rw [star_trivial,Matrix.sub_mulVec,Matrix.smul_mulVec,dotProduct_sub,dotProduct_smul,
    smul_eq_mul,gram_formula,curvature_formula,sub_nonneg]
  exact upper_without_max x k n p ku st _ (canonical x (combine a)).1 (D (combine a))

end FrameBudget
#check FrameBudget.price_limit
#print axioms FrameBudget.price_limit
#check FrameBudget.upper_without_max
#print axioms FrameBudget.upper_without_max
#check FrameBudget.off_max
#print axioms FrameBudget.off_max
