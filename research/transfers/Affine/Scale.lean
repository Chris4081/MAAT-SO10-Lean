import Affine.Bound

/- Exact one-orbital dilations, including at a zero occupation. -/
noncomputable section
namespace CPair
open Fock16 Purity16 DeletionFock16 Finset
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 3200000

def dil (x : Space) (j : Orb) (r : ℝ) : Space :=
  WithLp.toLp 2 fun s => if j ∈ s then (r : ℂ)*x s else x s

def joint (x : Space) (i j : Orb) : ℝ :=
  ∑ s, if i ∈ s ∧ j ∈ s then ‖x s‖^2 else 0

theorem joint_sym (x : Space) (i j : Orb) : joint x i j = joint x j i := by
  simp only [joint,and_comm]

theorem joint_row (x : Space) (hx : grade 4 x) (i : Orb) :
    ∑ j, joint x i j = 4 * occ x i := by
  unfold joint
  rw [sum_comm,occ_sum,mul_sum]
  refine sum_congr rfl fun s _ => ?_
  by_cases h : s.card = 4
  · by_cases hi : i ∈ s
    · simp only [hi,true_and,if_true,← sum_filter,filter_mem_eq_inter,univ_inter,
        sum_const,nsmul_eq_mul,h]
      norm_num
    · simp [hi]
  · simp [hx _ h]

theorem cover (x : Space) (n : ‖x‖^2=1) (i j k : Orb) :
    occ x k ≤ joint x i k + joint x j k + (1-occ x i-occ x j+joint x i j) := by
  rw [← n,EuclideanSpace.norm_sq_eq]
  simp only [occ_sum,joint,← sum_add_distrib,← sum_sub_distrib]
  refine sum_le_sum fun s _ => ?_
  split_ifs <;> first | linarith only [sq_nonneg ‖x s‖] | grind

theorem empty (x : Space) (n : ‖x‖^2=1) (i j : Orb) :
    0 ≤ 1 - occ x i - occ x j + joint x i j := by
  rw [← n,EuclideanSpace.norm_sq_eq]
  simp only [occ_sum,joint,← sum_add_distrib,← sum_sub_distrib]
  refine sum_nonneg fun s _ => ?_
  split_ifs <;> first | linarith only [sq_nonneg ‖x s‖] | grind

theorem dil_grade (x : Space) (hx : grade 4 x) (j : Orb) (r : ℝ) :
    grade 4 (dil x j r) := by
  intro s ne
  simp [dil,hx s ne]

theorem dil_norm (x : Space) (j : Orb) (r : ℝ) :
    ‖dil x j r‖^2 = ‖x‖^2+(r^2-1)*occ x j := by
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,occ_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  by_cases h : j ∈ s <;> simp [dil,h,mul_pow]; ring

theorem dil_occ (x : Space) (i j : Orb) (r : ℝ) :
    occ (dil x j r) i = occ x i+(r^2-1)*joint x i j := by
  rw [occ_sum,occ_sum,joint,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  by_cases h : j ∈ s <;> by_cases q : i ∈ s <;> simp [dil,h,q,mul_pow]; ring

theorem move_put (x : Space) (j k : Orb) (r : ℝ) (ne : j ≠ k) :
    put k (dil x j r) = dil (put k x) j r := by
  ext s : 1
  change _ = if j ∈ s then _ else _
  by_cases a : j ∈ s <;> by_cases b : k ∈ s <;> simp [put_at,dil,ne,a,b]; ring

theorem move_pair (x y : Space) (j : Orb) (r : ℝ) :
    pair (dil x j r) (dil y j r) = (r:ℂ)*pair x y := by
  rw [pair_formula,pair_formula,mul_sum]
  refine sum_congr rfl fun s _ => ?_
  by_cases h : j ∈ s <;> simp [dil,h] <;> ring

theorem dil_coeff (x : Space) (j k l : Orb) (r : ℝ) :
    coeff (dil x j r) k l =
      if k=j ∨ l=j then coeff x k l else (r:ℂ)*coeff x k l := by
  unfold coeff
  have eq : put j (dil x j r) = put j x := by
    ext s : 1
    simp [put_at,dil]
  have z (y : Space) : pair (dil y j r) (put j x) = pair y (put j x) := by
    rw [pair_formula,pair_formula]
    refine sum_congr rfl fun s _ => ?_
    by_cases h : j ∈ s <;> simp [dil,h,put_at]
  by_cases kj : k=j
  · subst k
    rw [if_pos (Or.inl rfl),eq]
    by_cases lj : l=j
    · rw [lj,eq]
    rw [move_put _ _ _ _ (Ne.symm lj),z]
  by_cases lj : l=j
  · subst l
    rw [if_pos (Or.inr rfl),eq,move_put _ _ _ _ (Ne.symm kj),
      pair_neg10,z,← pair_neg10]
  rw [if_neg (not_or.mpr ⟨kj,lj⟩),move_put _ _ _ _ (Ne.symm lj),
      move_put _ _ _ _ (Ne.symm kj),move_pair]

def shared (x : Space) (i j : Orb) := (∑ k, ∑ l,
    if (k=i ∨ l=i) ∨ (k=j ∨ l=j) then 0 else ‖coeff x k l‖^2)/2

theorem shared_sym (x : Space) (i j : Orb) : shared x i j = shared x j i := by
  unfold shared
  congr 1
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  simp only [or_comm (a:=(k=i ∨ l=i)) (b:=(k=j ∨ l=j))]

theorem dil_inc (x : Space) (i j : Orb) (r : ℝ) :
    inc (dil x j r) i = inc x i+(r^2-1)*shared x i j := by
  unfold inc wt shared
  rw [← mul_div_assoc,← add_div, mul_sum, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun l _ => ?_
  simp only [test,dil_coeff]
  by_cases a : k=i ∨ l=i <;> by_cases b : k=j ∨ l=j <;>
    simp [a,b,mul_pow]; ring
end CPair
