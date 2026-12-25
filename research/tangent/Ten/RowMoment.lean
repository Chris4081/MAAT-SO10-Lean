import Ten.Pairs
import Ten.Equations
import Mathlib.Algebra.QuadraticDiscriminant

/- Polarize only the first slot in the row estimate. This keeps all
   nine complementary directions in the same quadratic inequality. -/
noncomputable section
namespace Ten
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect
open DeletionFock16 (pair pair_formula pair_neg10 pair_put pair_bound)
open scoped ComplexConjugate
set_option maxHeartbeats 6900000

theorem row_bessel (z y : Space) :
    (∑ j, ‖pair z (put j y)‖^2) ≤ ‖z‖^2 * ‖y‖^2 := by
  let v : V Orb := WithLp.toLp 2 fun j => conj (pair z (put j y))
  have vv : ‖v‖^2 = ∑ j, ‖pair z (put j y)‖^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [v]
  have proj : pair z (create v y) = (‖v‖^2 : ℝ) := by
    rw [vv]
    simp only [create,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,
      smul_eq_mul,Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change conj (pair z (put j y)) * pair z (put j y) = _
    rw [Complex.conj_mul',Complex.ofReal_pow]
  have b := (pair_bound z (create v y)).trans
    (mul_le_mul_of_nonneg_left (Fock16.bound v y) (norm_nonneg _))
  rw [proj,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _),mul_left_comm] at b
  rw [← vv,← mul_pow]
  rcases (norm_nonneg v).eq_or_lt with q|q
  · rw [← q,zero_pow (by decide : 2 ≠ 0)]; exact sq_nonneg _
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [sq] at b
  exact le_of_mul_le_mul_left b q

theorem row_mixed (x y : Space) (i : Orb) :
    (∑ j, ‖pair (put i y) (put j x)‖^2) ≤ ‖put i y‖^2 * (‖x‖^2 - CPair.occ x i) := by
  have eq (j : Orb) : pair (put i y) (put j (CPair.dil x i 0)) = pair (put i y) (put j x) := by
    rw [pair_formula,pair_formula]
    refine Finset.sum_congr rfl fun A _ => ?_
    by_cases hi : i ∈ A
    · have h : i ∉ (Aᶜ.erase j) := by simp [hi]
      simp only [put_at,CPair.dil,PiLp.toLp_apply,h,if_false]
    · simp [put_at,hi]
  have e := row_bessel (put i y) (CPair.dil x i 0)
  simp_rw [eq,CPair.dil_norm] at e
  simpa only [zero_pow (by decide : 2 ≠ 0),zero_add,neg_one_mul,sub_eq_add_neg] using e

def weightedRow (x : Input) (r : ℝ) : Space :=
  WithLp.toLp 2 fun A => ((r + occSum x A : ℝ) : ℂ) * load x A

theorem row_polar (x : Input) (n : N x = 1) (r : ℝ) (i j : Orb) :
    2 * pair (put i (weightedRow x r)) (put j (load x)) =
      ((2*r + (4-t x i-t x j) : ℝ) : ℂ) * pair (put i (load x)) (put j (load x)) := by
  have flip : pair (put i (load x)) (put j (weightedRow x r)) =
      pair (put i (weightedRow x r)) (put j (load x)) := by
    rw [pair_neg10,← pair_put i,pc i j,map_neg,LinearMap.neg_apply,neg_neg,pair_put]
  rw [two_mul,← flip]
  conv_lhs => rhs; rw [flip]
  simp only [pair_formula,← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  by_cases hi : i ∈ A
  · by_cases hj : j ∈ Aᶜ
    · have eq : 4 - t x i - t x j = occSum x (A.erase i) + occSum x (Aᶜ.erase j) := by
        change 4 - t x i - t x j = (∑ k ∈ A.erase i, t x k) + ∑ k ∈ Aᶜ.erase j, t x k
        linarith only [Finset.sum_erase_add _ (t x) hi,Finset.sum_erase_add _ (t x) hj,
          Finset.sum_add_sum_compl A (t x),massTrace x n]
      rw [eq]
      simp only [put_at,hi,hj,if_true,weightedRow,PiLp.toLp_apply,Complex.ofReal_add,
        Complex.ofReal_mul,Complex.ofReal_ofNat]
      ring
    · simp [put_at,hj]
  · simp [put_at,hi]


def outsideSecond (x : Input) (i : Orb) := ∑ A : Finset Orb,
  if i ∈ A then 0 else (occSum x A)^2 * ‖load x A‖^2

def rowSecond (x : Input) (i : Orb) :=
  ∑ j, (4 - t x i - t x j)^2 * missing x i j

def rowFirst (x : Input) (i : Orb) := ∑ j, t x j * missing x i j

theorem row_norm (x : Input) (n : N x = 1) (dg : Diag x) (r : ℝ) (i : Orb) :
    ‖put i (weightedRow x r)‖^2 =
      r^2*(1-t x i) + 2*r*(56/27*(1-t x i)-h x i) + outsideSecond x i := by
  have mean : (∑ A, occSum x A * ‖load x A‖^2) = 56/27 := by
    rw [occMoment]
    simpa only [Diag,t,sq] using dg
  have total : (∑ A, ‖load x A‖^2) = 1 := by rw [← EuclideanSpace.norm_sq_eq,load_norm];exact n
  have form : 56/27*(1-t x i) - h x i =
      (∑ A : Finset Orb, if i ∈ A then 0 else occSum x A * ‖load x A‖^2) := by
    rw [mul_sub,mul_one,← sub_add_eq_sub_sub]
    conv_lhs => lhs;rw [← mean]
    unfold t h
    rw [CPair.occ_sum]
    simp only [Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun A _ => ?_
    by_cases hi : i ∈ A <;> simp only [hi,if_true,if_false] <;> ring
  rw [form,CPair.putnorm,EuclideanSpace.norm_sq_eq,CPair.occ_sum,← total]
  unfold t outsideSecond
  rw [CPair.occ_sum]
  simp only [Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun A _ => ?_
  by_cases hi : i ∈ A <;> simp only [hi,if_true,if_false,weightedRow,PiLp.toLp_apply,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs] <;> ring


theorem row_support (x : Input) (n : N x = 1) (dg : Diag x) (r : ℝ) (i : Orb) :
    4*r^2*(W x - w x i) + 4*r*((4 - t x i)*(W x - w x i) - rowFirst x i) +
      rowSecond x i ≤
      4*(1-t x i)*(r^2*(1-t x i) + 2*r*(56/27*(1-t x i)-h x i) + outsideSecond x i) := by
  have b := row_mixed (load x) (weightedRow x r) i
  rw [row_norm x n dg,load_norm,show ∑ i, ‖x i‖^2 = 1 from n] at b
  have rhs := mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ) ≤ 4)
  rw [mul_comm _ (1-CPair.occ (load x) i),← mul_assoc 4 (1-CPair.occ (load x) i)] at rhs
  apply le_trans _ rhs
  rw [← missing_row]
  unfold rowFirst rowSecond
  simp only [Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have e := congrArg (fun z : ℂ => ‖z‖^2) (row_polar x n r i j)
  simp only [norm_mul,mul_pow,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,sq_abs] at e
  rw [missing_sym x i j]
  unfold missing CPair.coeff
  linarith only [e]

theorem row_discriminant (A B M R T Z : ℝ)
    (test : ∀ r : ℝ, 4*r^2*R+4*r*T+Z ≤ 4*A*(r^2*A+2*r*M+B)) :
    0 ≤ 4*A*B-Z ∧ (T - 2*A*M)^2 ≤ (A^2-R)*(4*A*B-Z) := by
  have q (r : ℝ) : 0 ≤ 4*(A^2-R)*(r*r) + 4*(2*A*M-T)*r + (4*A*B-Z) := by
    linarith only [test r]
  have z := discrim_le_zero q
  unfold discrim at z
  exact ⟨by linarith only [test 0], by linarith only [z]⟩

theorem missing_moment (x : Input) (n : N x = 1) (dg : Diag x) (i : Orb) :
    let A := 1 - t x i
    let B := outsideSecond x i
    let M := (56/27)*A - h x i
    let R := W x - w x i
    let T := (4 - t x i)*R - rowFirst x i
    let Z := rowSecond x i
    0 ≤ 4*A*B-Z ∧ (T - 2*A*M)^2 ≤ (A^2-R)*(4*A*B-Z) :=
  row_discriminant _ _ _ _ _ _ (fun r => row_support x n dg r i)


theorem row_ceiling (x : Input) (i : Orb) (m : ℝ)
    (top : ∀ j : Orb, j ≠ i → t x j ≤ m) :
    rowFirst x i ≤ m*(W x - w x i) := by
  rw [← missing_row, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases e : j = i
  · simp [e,missing_diag]
  · exact mul_le_mul_of_nonneg_right (top j e) (missing_nonneg x i j)

theorem row_saturated (x : Input) (n : N x = 1) (dg : Diag x) (i : Orb)
    (sat : W x - w x i = (1-t x i)^2) :
    rowFirst x i = 2*(1-t x i)*h x i - (4/27+t x i)*(1-t x i)^2 := by
  have b := (missing_moment x n dg i).2
  rw [sat,sub_self,zero_mul] at b
  have z := sq_eq_zero_iff.mp (le_antisymm b (sq_nonneg _))
  linarith only [z]

theorem row_saturated_bound (x : Input) (n : N x = 1) (dg : Diag x) (i : Orb)
    (sat : W x - w x i = (1-t x i)^2) (lt : t x i < 1)
    (m : ℝ) (top : ∀ j : Orb, j ≠ i → t x j ≤ m) :
    2*h x i ≤ (1-t x i)*(t x i + m + 4/27) := by
  have b := row_ceiling x i m top
  rw [row_saturated x n dg i sat, sat] at b
  apply le_of_mul_le_mul_left _ (sub_pos.mpr lt)
  linarith only [b]

theorem row_cauchy (x : Input) (i : Orb) :
    ((4-t x i)*(W x - w x i) - rowFirst x i)^2 ≤
      (W x - w x i) * rowSecond x i := by
  let v (j : Orb) := ‖CPair.coeff (load x) i j‖
  let u (j : Orb) := (4-t x i-t x j)*v j
  have b := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v u
  have c : ∑ j, v j * u j = (4-t x i)*(W x-w x i) - rowFirst x i := by
    rw [← missing_row, Finset.mul_sum,rowFirst,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold v u missing
    ring
  have d : ∑ j, u j ^ 2 = rowSecond x i := by
    simp only [u,v,rowSecond,missing,mul_pow]
  rw [c,d] at b
  rw [← missing_row] at b ⊢
  exact b

theorem row_variance (x : Input) (n : N x = 1) (dg : Diag x) (i : Orb) :
    let A := 1 - t x i
    let B := outsideSecond x i
    let M := (56/27)*A - h x i
    let R := W x - w x i
    let T := (4 - t x i)*R - rowFirst x i
    (A*T - 2*R*M)^2 ≤ 4*R*(A^2-R)*(A*B-M^2) := by
  have rn := sub_nonneg.mpr (weight_le x i)
  have dn : 0 ≤ (1-t x i)^2 - (W x - w x i) := by
    have q := missing_control (load x) i
    rw [load_norm,show ∑ i, ‖x i‖^2 = 1 from n] at q
    rw [← missing_row]
    apply sub_nonneg.mpr
    apply le_trans _ q
    exact Finset.sum_le_sum fun j _ => (missing_sym x i j).le
  dsimp only
  linarith only [mul_le_mul_of_nonneg_left (missing_moment x n dg i).2 rn,
    mul_le_mul_of_nonneg_left (row_cauchy x i) dn]


/-- Stable upper bound. The common row factor is retained, allowing
    R=0 and t_i=1 without division. -/
theorem row_ceiling_stable (x : Input) (n : N x = 1) (dg : Diag x)
    (i : Orb) (m : ℝ) (top : ∀ j : Orb, j ≠ i → t x j ≤ m) :
    let A := 1 - t x i
    let B := outsideSecond x i
    let M := (56/27)*A - h x i
    let R := W x - w x i
    (max 0 (R*(2*h x i - A*(t x i + m + 4/27))))^2 ≤
      4*R*(A^2-R)*(A*B-M^2) := by
  have pos : 0 ≤ 1 - t x i := by
    have q := CPair.putnorm (load x) i
    rw [load_norm,show ∑ i, ‖x i‖^2 = 1 from n] at q
    exact (sq_nonneg _).trans_eq q
  apply le_trans _ (row_variance x n dg i)
  apply sq_le_sq.mpr
  rw [abs_of_nonneg (le_max_left _ _)]
  apply max_le (abs_nonneg _)
  apply le_trans _ (le_abs_self _)
  linarith only [mul_le_mul_of_nonneg_left (row_ceiling x i m top) pos]

end Ten
#check Ten.row_bessel
#print axioms Ten.row_bessel
#check Ten.row_mixed
#print axioms Ten.row_mixed
#check Ten.row_polar
#print axioms Ten.row_polar
#check Ten.row_norm
#print axioms Ten.row_norm
#check Ten.row_support
#print axioms Ten.row_support
#check Ten.row_discriminant
#print axioms Ten.row_discriminant
#check Ten.missing_moment
#print axioms Ten.missing_moment
#check Ten.row_ceiling
#print axioms Ten.row_ceiling
#check Ten.row_saturated
#print axioms Ten.row_saturated
#check Ten.row_saturated_bound
#print axioms Ten.row_saturated_bound
#check Ten.row_cauchy
#print axioms Ten.row_cauchy
#check Ten.row_variance
#print axioms Ten.row_variance
#check Ten.row_ceiling_stable
#print axioms Ten.row_ceiling_stable
