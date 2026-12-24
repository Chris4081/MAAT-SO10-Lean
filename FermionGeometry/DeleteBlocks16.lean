import FermionGeometry.DeleteMass16
noncomputable section
namespace DeletionFock16
open Fock16
set_option maxHeartbeats 2600000
def first : Fin 4 ↪ Fin 10 := Fin.castAddEmb 6
def last : Fin 6 ↪ Fin 10 := Fin.natAddEmb 4
def coeff (X : H (Fin 10)) (i j : Fin 10) := pair (put i X) (put j X)
def yn (X : H (Fin 10)) : ℝ := ∑ i : Fin 4, ∑ j : Fin 4 with i < j, ‖coeff X (first i) (first j)‖^2
def vn (X : H (Fin 10)) : ℝ := ∑ i : Fin 4, ∑ j : Fin 6, ‖coeff X (first i) (last j)‖^2
def mn (X : H (Fin 10)) : ℝ := ∑ i : Fin 6, ∑ j : Fin 6 with i < j, ‖coeff X (last i) (last j)‖^2

theorem coeff_skew (X : H (Fin 10)) (i j : Fin 10) : coeff X i j = -coeff X j i := by
  have t := skew (axis i) (axis j) X
  rw [create_axis, create_axis] at t
  unfold coeff
  rw [pair_put,pair_put j,t,map_neg]

theorem coeff_diag (X : H (Fin 10)) (i : Fin 10) : coeff X i i = 0 := by
  have p := coeff_skew X i i
  have h : 2*coeff X i i = 0 := by
    rw [two_mul,add_eq_zero_iff_eq_neg];exact p
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)

theorem split_ten (f : Fin 10 → ℝ) :
    ∑ i, f i = (∑ i, f (first i)) + ∑ j, f (last j) :=
  Fin.sum_univ_add (a:=4) (b:=6) f

theorem split_total (X : H (Fin 10)) :
    (∑ i, ∑ j with i < j, ‖pair (put i X) (put j X)‖^2) = mn X+vn X+yn X := by
  have a : ∀ i j, first i < first j ↔ i < j := by decide
  have b : ∀ i j, last i < last j ↔ i < j := by decide
  have c : ∀ i j, first i < last j := by decide
  have d : ∀ i j, ¬last i < first j := by decide
  change (∑ i, ∑ j with i < j, ‖coeff X i j‖^2) = _
  rw [split_ten]
  simp only [Finset.sum_filter,split_ten,a,b,c,d,if_true,if_false,Finset.sum_const_zero,
    zero_add,Finset.sum_add_distrib]
  unfold mn vn yn
  simp only [Finset.sum_filter]
  ring

theorem inner_count (X : H (Fin 10)) :
    (∑ i, ∑ j, ‖coeff X (first i) (first j)‖^2) = 2*yn X := by
  let f (i j : Fin 4) := if i < j then ‖coeff X (first i) (first j)‖^2 else 0
  have h (i j : Fin 4) : ‖coeff X (first i) (first j)‖^2 = f i j+f j i := by
    rcases lt_trichotomy i j with p|rfl|p
    · simp [f,p,not_lt.mpr p.le]
    · simp [f,coeff_diag]
    · simp [f,p,not_lt.mpr p.le]
      rw [coeff_skew,norm_neg]
  have r : yn X = ∑ i, ∑ j, f i j := by simp only [yn,f, Finset.sum_filter]
  rw [r,two_mul]
  simp only [h,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f:=fun i j => f j i)]

theorem split_low (X : H (Fin 10)) :
    (∑ i, ‖sq X (axis (first i))‖^2) = vn X + 2*yn X := by
  simp only [EuclideanSpace.norm_sq_eq,split_ten,sq_apply,create_axis,
    Finset.sum_add_distrib]
  rw [add_comm]
  exact congrArg (fun x => vn X + x) (inner_count X)

theorem scaled_split (X : H (Fin 10)) :
    vn (scaled first X) + 2 * yn (scaled first X) ≤
      (High15.I (mass first X 1) (mass first X 2) (mass first X 3) (mass first X 4))^2/4 := by
  rw [← split_low]
  exact scaled_bound first X

end DeletionFock16
