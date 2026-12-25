import Connect.Endpoint
noncomputable section
namespace Connect
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16
set_option maxHeartbeats 6300000

def occSum (x : Input) (A : Finset Orb) := ∑ i ∈ A, CPair.occ (load x) i

theorem occ_support (x y : Input) (A : Finset Orb) (r : ℝ)
    (diag : ∑ i, CPair.occ (load x) i ^ 2 = 56/27)
    (row : ∀ i, CPair.occ (load y) i =
      CPair.occ (load x) i + r * (if i ∈ A then 1 else 0)) :
    56/27 + 2*r*occSum x A ≤ S y := by
  rw [S_purity]
  apply le_trans _ (Slater.diag_lower y)
  have f : (∑ i, (CPair.occ (load x) i ^ 2 +
      2*r*(if i ∈ A then CPair.occ (load x) i else 0))) ≤ ∑ i, CPair.occ (load y) i ^ 2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [row]
    by_cases h : i ∈ A
    · simp only [h,if_true,mul_one]
      linarith only [sq_nonneg r]
    · simp [h]
  rw [Finset.sum_add_distrib,diag,←Finset.mul_sum,Finset.sum_ite_mem,Finset.univ_inter] at f
  exact f

theorem row_slope (x : Input) (A : Finset Orb) (u : Input)
    (p : P₁ x = 7/54)
    (diag : ∑ i, CPair.occ (load x) i ^ 2 = 56/27)
    (norm : ∀ t : ℝ, N (line x u t) = 1 + (2*t+t^2)*‖load x A‖^2)
    (occ : ∀ (t : ℝ) i, CPair.occ (load (line x u t)) i =
      CPair.occ (load x) i + (2*t+t^2)*‖load x A‖^2 * (if i ∈ A then 1 else 0)) :
    normalResponse x u = 4*‖load x A‖^2 * (occSum x A - 56/27) := by
  let r (t : ℝ) := (2*t+t^2)*‖load x A‖^2
  have dr : HasDerivAt r (2*‖load x A‖^2) 0 := by
    have dt := hasDerivAt_id' (0:ℝ)
    convert (((dt.const_mul 2).add (dt.pow 2)).mul_const (‖load x A‖^2)) using 1
    norm_num
  have df : HasDerivAt (fun t => level (line x u t)) (normalResponse x u) 0 :=
    (q_diff (quartics x u).2).hasDerivAt
  have dd := df.sub (((((dr.const_mul 2).mul_const (occSum x A)).const_add (56/27))).sub
    (((dr.const_add 1).pow 2).const_mul (56/27)))
  have d := min_deriv (fun t => sub_nonneg.mpr (show
      56/27 + 2*r t*occSum x A - (56/27)*(1+r t)^2 ≤ level (line x u t) from by
      unfold level
      rw [norm]
      exact sub_le_sub (occ_support x _ A (r t) diag (occ t)) le_rfl)) (by
        rw [level,S_purity, norm, origin, p]
        norm_num [r]) dd
  simp only [r,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul,add_zero] at d
  linarith only [d]

end Connect
#check Connect.occ_support
#print axioms Connect.occ_support
#check Connect.row_slope
#print axioms Connect.row_slope
