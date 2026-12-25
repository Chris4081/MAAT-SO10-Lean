import Ten.Main
import Ten.ELNorm
noncomputable section
namespace Ten
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect
open scoped ComplexConjugate
set_option maxHeartbeats 6500000

def mu (k : ℝ) := (9-k)/9

def price (x : Input) := ∑ i, t x i * (W x - w x i)

theorem weighted_h (x : Input) (n : N x = 1) (dg : Diag x) :
    (∑ i, t x i*h x i) = Var x := by
  have mean : (∑ A, occSum x A * ‖load x A‖^2) = 56/27 := by
    rw [occMoment]
    simpa only [Diag,t,sq] using dg
  simp only [h,Finset.mul_sum,mul_ite,mul_zero]
  rw [Finset.sum_comm,varMoment x n dg]
  conv_rhs => rhs; rw [sq,← mean]
  rw [Finset.mul_sum,←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.sum_ite_mem,Finset.univ_inter,← Finset.sum_mul]
  change occSum x A * _ = _
  rw [mean]
  ring

theorem budget (x : Input) (n : N x = 1) (dg : Diag x) (k : ℝ) (e : Eqns x k) :
    2 * mu k * Var x = 4/27 * W x + price x := by
  have eq (i : Orb) : 2 * mu k * (t x i * h x i) =
      2 * t x i ^ 2 * W x - t x i * W x + t x i * (W x - w x i) := by
    unfold mu
    linear_combination 2/9 * t x i * e i
  have E := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => eq i)
  rw [←Finset.mul_sum,weighted_h x n dg,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      ←Finset.sum_mul,←Finset.sum_mul,←Finset.mul_sum,massTrace x n] at E
  unfold Diag at dg
  rw [dg] at E
  unfold price
  linarith only [E]

theorem floor_ceiling (x : Input) (n : N x = 1) (i : Orb) :
    W x ≤ 1+4*t x i-5*(t x i)^2 := by
  have d := missing_control (load x) i
  have c := CPair.incident _ (load_grade x) i
  have v : ‖load x‖^2 = 1 := (load_norm x).trans n
  have row : (∑ j, ‖CPair.coeff (load x) j i‖ ^ 2) = W x - w x i := by
    rw [←missing_row]
    exact Finset.sum_congr rfl fun j _ => missing_sym x j i
  rw [row,v] at d
  rw [v] at c
  unfold t w at *
  linarith only [d,c]

theorem uniform_floor (x : Input) (n : N x = 1) (b : 31/27 ≤ W x) (i : Orb) :
    7/180 < t x i ∧ t x i < 137/180 := by
  have g : 0 < (t x i-7/180)*(137/180-t x i) := by
    linarith only [b,floor_ceiling x n i]
  constructor <;> by_contra! h' <;>
    first | exact (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr h') (by linarith only [h']))) g
          | exact (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos
      (by linarith only [h']) (sub_nonpos.mpr h'))) g

theorem price_lower (x : Input) (n : N x = 1) (b : 31/27 ≤ W x) :
    7/90 * W x ≤ price x := by
  have l : ∑ i, 7/180 * (∑ j, missing x i j) ≤ price x := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [missing_row]
    exact mul_le_mul_of_nonneg_right (uniform_floor x n b i).1.le
      (sub_nonneg.mpr (weight_le x i))
  rw [←Finset.mul_sum,missing_total] at l
  linarith only [l]

theorem var_upper (x : Input) (n : N x = 1) (p : P₁ x = 7/54) (dg : Diag x) :
    Var x ≤ 3328/3645 := by
  have a := variance_bound x n p dg
  rw [varianceIdentity x (weighted x) n p dg (fun _ => rfl),←varMoment x n dg] at a
  linarith only [a]

theorem cap_ten (x : Input) (n : N x = 1) (p : P₁ x = 7/54) (dg : Diag x)
    (b : 31/27 ≤ W x) (k : ℝ) (e : Eqns x k) : k < 31/4 := by
  have v : 0 ≤ Var x :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have f := budget x n dg k e
  unfold mu at f
  by_contra! c
  linarith only [f,b,price_lower x n b,var_upper x n p dg,
    mul_nonneg (sub_nonneg.mpr c) v]

end Ten
#check Ten.weighted_h
#print axioms Ten.weighted_h
#check Ten.budget
#print axioms Ten.budget
#check Ten.floor_ceiling
#print axioms Ten.floor_ceiling
#check Ten.uniform_floor
#print axioms Ten.uniform_floor
#check Ten.price_lower
#print axioms Ten.price_lower
#check Ten.var_upper
#print axioms Ten.var_upper
#check Ten.cap_ten
#print axioms Ten.cap_ten
