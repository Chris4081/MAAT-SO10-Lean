import Affine.Scale

/- A missing orbital confines the complementary skew matrix to one row and
   column. Its pair creation therefore factors into two single creations. -/
noncomputable section
namespace CPair
open Fock16 Purity16 DeletionFock16 Finset
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 3200000
def Star (w : Form) (j : Orb) := ∀ k l, k ≠ j → l ≠ j → w k l = 0

theorem absent {x : Space} {j : Orb} (e : take j x = 0) : Star (coeff x) j := by
  intro k l kj lj
  have a := cut_pair (put l x) (put k x) j
  rw [cut_put x j l lj.symm,cut_put x j k kj.symm,e,map_zero,map_zero,map_zero,
    map_zero,LinearMap.zero_apply,map_zero,add_zero] at a
  exact a.symm

theorem row_sum {E : Type} [AddCommMonoid E] (f : Orb → Orb → E) (g : Orb → E)
    (j : Orb) (e : ∀ k l, f k l = (if k=j then g l else 0)+(if l=j then g k else 0)) :
    (∑ k, ∑ l, f k l) = (∑ l, g l) + ∑ l, g l := by
  simp only [e,sum_add_distrib]
  rw [sum_comm (f:=fun k l => if k=j then g l else 0)]
  simp

theorem star_energy {w : Form} (h : Alt w) {j : Orb} (e : Star w j) :
    wt w = ‖row w j‖^2 := by
  have z : w j j = 0 := by linear_combination (h j j)/2
  have eq (k l : Orb) : ‖w k l‖^2 = (if k=j then ‖w j l‖^2 else 0) +
      (if l=j then ‖w j k‖^2 else 0) := by
    by_cases kj : k=j
    · subst k;simp [z]
    by_cases lj : l=j
    · subst l;rw [if_neg kj,if_pos rfl,h k j,norm_neg,zero_add]
    simp [e k l kj lj,kj,lj]
  rw [wt,EuclideanSpace.norm_sq_eq]
  rw [row_sum (fun k l => ‖w k l‖^2) (fun k => ‖w j k‖^2) j eq]
  change ((∑ l, ‖w j l‖^2) + _) / 2 = ∑ l, ‖w j l‖^2
  ring

theorem star_maker {w : Form} (h : Alt w) {j : Orb} (e : Star w j) (y : Space) :
    make w y = put j (up w j y) := by
  have z : w j j = 0 := by linear_combination (h j j)/2
  have eq (k l : Orb) : w k l • put k (put l y) =
      (if k=j then w j l • put j (put l y) else 0) +
      (if l=j then w j k • put j (put k y) else 0) := by
    by_cases kj : k=j
    · subst k;simp [z]
    by_cases lj : l=j
    · subst l;rw [if_neg kj,if_pos rfl,h k j,pc k j,neg_smul,smul_neg,neg_neg,zero_add]
    simp [e k l kj lj,kj,lj]
  unfold make
  simp only [ups,map_sum,map_smul]
  rw [row_sum (fun k l => w k l • put k (put l y)) (fun k => w j k • put j (put k y)) j eq]
  module

theorem star_inc {x : Space} {j : Orb} (e : take j x = 0) (i : Orb) :
    inc x i ≤ 4*occ x i*(‖x‖^2-occ x i) := by
  have w : Star (test x i) j := by
    intro k l kj lj
    simp [test,absent e k l kj lj]
  have q : ‖make (test x i) (take i x)‖^2 ≤ inc x i*occ x i := by
    rw [star_maker (alt_test x i) w,putnorm,inc,star_energy (alt_test x i) w]
    have a := pow_le_pow_left₀ (norm_nonneg _) (Fock16.bound (row (test x i) j) (take i x)) 2
    rw [mul_pow] at a
    unfold up occ
    exact (sub_le_self _ (sq_nonneg _)).trans a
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

def D (x : Space) := 4*(‖x‖^2)^2 - ∑ i, occ x i ^ 2
theorem diag_total {x : Space} (hx : grade 4 x) :
    (∑ i, occ x i*(‖x‖^2-occ x i)) = D x := by
  unfold D occ
  simp only [mul_sub,←pow_two,sum_sub_distrib,← sum_mul,trace_take x hx]
  norm_num;ring

theorem diag_sharp {x : Space} (hx : grade 4 x) : 4*wt (coeff x) ≤ 3*D x := by
  have b := sum_le_sum (s:=univ) fun i _ => incident x hx i
  simp only [mul_assoc,← mul_sum,diag_total hx,count_inc] at b
  linarith only [b]

theorem star_bound {x : Space} (hx : grade 4 x) {j : Orb} (e : take j x = 0) :
    2*wt (coeff x) ≤ D x := by
  have b := sum_le_sum (s:=univ) fun i _ => star_inc e i
  simp only [mul_assoc,← mul_sum,diag_total hx,count_inc] at b
  linarith only [b]

theorem removed (x : Space) (j : Orb) : take j (dil x j 0) = 0 := by
  ext s : 1
  simp [take_at,dil]

theorem dil_W (x : Space) (j : Orb) (r : ℝ) :
    wt (coeff (dil x j r)) = wt (coeff x)+(r^2-1)*inc x j := by
  unfold inc wt
  rw [← mul_div_assoc,← add_div, mul_sum, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun l _ => ?_
  simp only [test,dil_coeff]
  by_cases a : k=j ∨ l=j <;> simp [a,mul_pow]; ring
#print axioms star_bound
end CPair
