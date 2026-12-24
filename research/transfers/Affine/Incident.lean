import Affine.Sharp

/- The contribution containing an orbital is measured by a complementary
   skew matrix with the corresponding row and column removed. -/
noncomputable section
namespace CPair
open Fock16 Purity16 DeletionFock16
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 3200000
def occ (x : Space) (i : Orb) := ‖take i x‖^2
def coeff (x : Space) (j k : Orb) := pair (put k x) (put j x)
def test (x : Space) (i : Orb) : Form := fun j k =>
  if j = i ∨ k = i then 0 else conj (coeff x j k)
def inc (x : Space) (i : Orb) := wt (test x i)
theorem alt_test (x : Space) (i : Orb) : Alt (test x i) := by
  intro j k
  unfold test coeff
  rw [pair_neg10 (put k x) (put j x)]
  by_cases a : j=i <;> by_cases b : k=i <;> simp [a,b]

theorem putnorm (x : Space) (i : Orb) : ‖put i x‖^2 = ‖x‖^2-occ x i := by
  have a := pyth (axis i) x
  rw [create_axis] at a
  apply eq_sub_of_add_eq
  simpa [lower,axis,EuclideanSpace.single_apply,ite_smul,occ] using a

theorem cut_pair (x y : Space) (i : Orb) :
    pair (put i (take i x)) y + pair x (put i (take i y)) = pair x y := by
  simp only [pair_formula,← Finset.sum_add_distrib,put_take_at]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : i ∈ s <;> simp [h]

theorem cut_put (x : Space) (i j : Orb) (h : i ≠ j) :
    put i (take i (put j x)) = put j (put i (take i x)) := by
  rw [car',if_neg h,zero_sub,map_neg,pc i j,neg_neg]

theorem local_term (x : Space) {i j k : Orb} (hj : i ≠ j) (hk : i ≠ k) :
    2 * pair (put j (put k (take i x))) (put i x) = coeff x j k := by
  have c := cut_pair (put k x) (put j x) i
  have e (z : Space) : pair (put k x) (put j z) = pair (put k z) (put j x) := by
    rw [pair_neg10,← pair_put k,pc k j,map_neg,LinearMap.neg_apply,neg_neg,pair_put]
  rw [cut_put x i k hk,cut_put x i j hj,e] at c
  rw [← pair_put i,pc i j,pc i k,map_neg (put j),neg_neg,pair_put j,two_mul]
  exact c

theorem dual_value (x : Space) (i : Orb) :
    2*pair (make (test x i) (take i x)) (put i x) = (inc x i : ℂ) := by
  simp only [make,ups,map_smul,map_sum,LinearMap.sum_apply,LinearMap.smul_apply,
    smul_eq_mul,inc,wt,Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_sum,
    Finset.sum_div,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  by_cases h : j=i ∨ k=i
  · simp [test,h]
  rw [test,if_neg h]
  have e := local_term x (Ne.symm (not_or.mp h).1) (Ne.symm (not_or.mp h).2)
  rw [Complex.norm_conj,Complex.sq_norm,← Complex.mul_conj]
  linear_combination (conj (coeff x j k)/2) * e

theorem incident (x : Space) (hx : grade 4 x) (i : Orb) :
    inc x i ≤ 6*occ x i*(‖x‖^2-occ x i) := by
  have t : take i (take i x) = 0 := by
    ext s : 1
    simp [take_at]
  have q := sharp (alt_test x i) (down hx i) t
  change _ ≤ 3/2*inc x i*occ x i at q
  have a : 0 ≤ inc x i := by unfold inc wt; positivity
  have b := congrArg (fun z : ℂ => ‖z‖) (dual_value x i)
  simp only [norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_of_nonneg a] at b
  have c := pow_le_pow_left₀ (norm_nonneg _) (pair_bound (make (test x i) (take i x)) (put i x)) 2
  rw [mul_pow] at c
  rw [← putnorm]
  rcases a.eq_or_lt with h|h
  · rw [← h];unfold occ; positivity
  apply le_of_mul_le_mul_left _ h
  nlinarith only [congrArg (fun z : ℝ => z^2) b,c,mul_le_mul_of_nonneg_right q (sq_nonneg ‖put i x‖)]

theorem count_inc (x : Space) : ∑ i, inc x i = 8*wt (coeff x) := by
  have per (j k : Orb) : ∑ i, ‖test x i j k‖^2 = 8*‖coeff x j k‖^2 := by
    by_cases h : j=k
    · subst k
      have z : coeff x j j = 0 := by
        have a := pair_neg10 (put j x) (put j x)
        unfold coeff
        linear_combination a/2
      simp [test,z]
    have r (i : Orb) : ‖test x i j k‖^2 = ‖coeff x j k‖^2 -
        (if j=i then ‖coeff x j k‖^2 else 0) - (if k=i then ‖coeff x j k‖^2 else 0) := by
      by_cases ji : j=i
      · subst i; simp [test,Ne.symm h]
      by_cases ki : k=i <;> simp [test,ki,ji]
    simp only [r,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
      Finset.sum_ite_eq,Finset.mem_univ,if_true,nsmul_eq_mul]
    norm_num [Orb];ring
  simp only [inc,wt,← Finset.sum_div]
  rw [Finset.sum_comm]
  simp_rw [show ∀ j, (∑ i, ∑ k, ‖test x i j k‖^2) = ∑ k, 8*‖coeff x j k‖^2 from
    fun j => by rw [Finset.sum_comm];simp_rw [per],← Finset.mul_sum]
  ring

theorem weight (x : Space) : wt (coeff x) =
    ∑ i : Orb, ∑ j : Orb with i < j, ‖pair (put i x) (put j x)‖^2 := by
  let f (i j : Orb) := ‖pair (put i x) (put j x)‖^2
  have h (i j : Orb) : ‖coeff x i j‖^2 =
      (if i < j then f i j else 0) + (if j < i then f j i else 0) := by
    rcases lt_trichotomy i j with l|rfl|l
    · rw [if_pos l,if_neg (not_lt.mpr l.le),add_zero,coeff,pair_neg10,norm_neg]
    · have a : coeff x i i = 0 := by
        unfold coeff
        linear_combination (pair_neg10 (put i x) (put i x))/2
      simp [a]
    · rw [if_pos l,if_neg (not_lt.mpr l.le),zero_add];rfl
  simp only [wt,h,Finset.sum_add_distrib,Finset.sum_filter]
  rw [Finset.sum_comm (f:=fun i j => if j < i then f j i else 0)]
  unfold f
  ring

#print axioms incident
end CPair
