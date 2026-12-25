import Connect.OccSlope
import Connect.SingularOcc

/- Weight each determinant by the sum of its occupied diagonal entries.
   The level slope is four times the resulting weighted variance. -/
noncomputable section
namespace Connect
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16
set_option maxHeartbeats 6300000

theorem occMoment (x y : Input) :
    (∑ A, occSum x A * ‖load y A‖^2) =
      ∑ i, CPair.occ (load x) i * CPair.occ (load y) i := by
  have f (i : Orb) : CPair.occ (load x) i * CPair.occ (load y) i =
      ∑ A : Finset Orb, if i ∈ A then CPair.occ (load x) i * ‖load y A‖^2 else 0 := by
    rw [CPair.occ_sum (load y),Finset.mul_sum]
    simp only [mul_ite,mul_zero]
  simp_rw [f]
  rw [Finset.sum_comm (f := fun i A => if i ∈ A then CPair.occ (load x) i * ‖load y A‖^2 else 0)]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [occSum,Finset.sum_mul,Finset.sum_ite_mem,Finset.univ_inter]

theorem weightedVariation (x u : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (diag : ∑ i, CPair.occ (load x) i ^ 2 = 56/27)
    (direction : ∀ j, u j = (occSum x (numbering j).val : ℂ) * x j) :
    HasDerivAt (fun t => N (line x u t)) (2*(56/27)) 0 ∧ 0 ≤ normalResponse x u := by
  let m := ∑ A, (occSum x A)^2 * ‖load x A‖^2
  have mean : (∑ A, occSum x A * ‖load x A‖^2) = 56/27 := by
    rw [occMoment]
    simpa only [sq] using diag
  have total : (∑ A, ‖load x A‖^2) = 1 := by rw [← EuclideanSpace.norm_sq_eq,load_norm];exact n
  have var : (56/27 : ℝ)^2 ≤ m := by
    have h : 0 ≤ ∑ A, ((occSum x A)^2*‖load x A‖^2 -
        2*(56/27)*(occSum x A*‖load x A‖^2) + (56/27)^2*‖load x A‖^2) := by
      refine Finset.sum_nonneg fun A _ => ?_
      linarith only [mul_nonneg (sq_nonneg (occSum x A - 56/27)) (sq_nonneg ‖load x A‖)]
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,
      mean,total] at h
    unfold m
    linarith only [h]
  have coeff (t : ℝ) (A : Finset Orb) :
      ‖load (line x u t) A‖^2 = (1+t*occSum x A)^2*‖load x A‖^2 := by
    by_cases h : A.card=4
    · have e : load (line x u t) A = ((1+t*occSum x A : ℝ) : ℂ)*load x A := by
        rw [load_at _ ⟨A,h⟩,load_at x ⟨A,h⟩]
        simp only [line,direction,Equiv.apply_symm_apply,Complex.ofReal_add,Complex.ofReal_mul,
          Complex.ofReal_one]
        ring
      rw [e,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    · simp [load_grade _ A h]
  have norm (t : ℝ) : N (line x u t) = 1 + t*(2*(56/27)) + t^2*m := by
    unfold N m
    rw [← load_norm,EuclideanSpace.norm_sq_eq,← mean,← total]
    simp only [Finset.mul_sum,←Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [coeff]
    ring
  have dt := hasDerivAt_id' (0:ℝ)
  have dn : HasDerivAt (fun t => N (line x u t)) (2*(56/27)) 0 := by
    rw [funext norm]
    convert (((dt.mul_const (2*(56/27))).const_add 1).add ((dt.pow 2).mul_const m)) using 1
    norm_num
  refine ⟨dn,?_⟩
  have low (t : ℝ) : 56/27 + t*(4*m) ≤ S (line x u t) := by
    let y := line x u t
    have est : (∑ i, (2*(CPair.occ (load x) i * CPair.occ (load y) i) -
        CPair.occ (load x) i ^ 2)) ≤ ∑ i, CPair.occ (load y) i ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      linarith only [sq_nonneg (CPair.occ (load y) i - CPair.occ (load x) i)]
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,diag,← occMoment] at est
    rw [S_purity]
    apply le_trans _ (est.trans (Slater.diag_lower y))
    rw [← mean]
    unfold m y
    rw [le_sub_iff_add_le]
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun A _ => ?_
    rw [coeff]
    have pos : 0 ≤ occSum x A := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith only [mul_nonneg (mul_nonneg (sq_nonneg t) (pow_nonneg pos 3))
      (sq_nonneg ‖load x A‖)]
  have df : HasDerivAt (fun t => level (line x u t)) (normalResponse x u) 0 :=
    (q_diff (quartics x u).2).hasDerivAt
  have dd := df.sub ((((dt.mul_const (4*m)).const_add (56/27))).sub
    ((dn.pow 2).const_mul (56/27)))
  have d := min_deriv (fun t => sub_nonneg.mpr (show
      56/27 + t*(4*m) - (56/27)*N (line x u t)^2 ≤ level (line x u t) from
        sub_le_sub (low t) le_rfl)) (by
        rw [level,S_purity,origin,p]
        norm_num) dd
  simp only [origin,n] at d
  linarith only [d,var]

end Connect
#check Connect.occMoment
#print axioms Connect.occMoment
#check Connect.weightedVariation
#print axioms Connect.weightedVariation
