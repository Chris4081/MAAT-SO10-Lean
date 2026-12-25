import New91.Cut
/-! Sectorwise linear estimates and combined five-axis threshold. -/
noncomputable section
namespace New91
open Purity16 Fock16 Finset DeletionFock16
set_option maxHeartbeats 1500000

def A (x : Space) := ∑ i, ‖create (axis (bot i)) (scale x U)‖^2
def B (x : Space) := ∑ i, ‖create (axis (top i)) (scale x T)‖^2

theorem count_bot (s : Finset Orb) : (∑ i, if bot i ∈ s then (1:ℝ) else 0) =
    s.card - (count s : ℝ) := by
  have t := split (fun i => if i ∈ s then (1:ℝ) else 0)
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one] at t
  simp only [count,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  linarith only [t]

theorem lin (x : Space) (hx : grade 4 x) (h : ‖x‖^2 = 1) (a b c d : ℝ)
    (u : ∀ k : ℕ, k ≤ 4 → a*(1+(k:ℝ))*U k + b*(5-(k:ℝ))*T k ≤ c+d*(4-(k:ℝ))) :
    a*A x + b*B x ≤ c + d*(4-S x) := by
  have w (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i) (j : Orb) :
      ‖create (axis j) (scale x p)‖^2 =
      ∑ s, (1-(if j ∈ s then (1:ℝ) else 0)) * (p (count s)*‖x s‖^2) := by
    rw [create_axis_norm]
    refine sum_congr rfl fun s _ => ?_
    by_cases hj : j ∈ s
    · simp [hj]
    simp only [hj,if_false,sub_zero,one_mul,scale_apply,norm_mul,Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt (hp _)]
  have row (e : Fin 5 ↪ Orb) (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i) :
      (∑ i, ‖create (axis (e i)) (scale x p)‖^2) =
      ∑ s, (5-(∑ i, if e i ∈ s then (1:ℝ) else 0)) * (p (count s)*‖x s‖^2) := by
    simp only [w p hp]
    rw [sum_comm]
    simp only [← sum_mul, sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_one,Nat.cast_ofNat]
  have sp : S x = ∑ s, (count s : ℝ)*‖x s‖^2 := by
    simp only [S,CPair.occ_sum]
    rw [sum_comm]
    simp only [count,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,sum_mul,ite_mul,one_mul,zero_mul]
  have up (s : Finset Orb) : (∑ i, if top i ∈ s then (1:ℝ) else 0) = count s := by
    simp [count]
  have rr : c + d*(4-S x) = c*‖x‖^2 + d*(4*‖x‖^2-S x) := by rw [h];ring
  rw [A,B,row bot U Upos,row top T Tpos,rr,sp,EuclideanSpace.norm_sq_eq]
  simp only [up,count_bot,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_le_sum fun s _ => ?_
  by_cases hs : s.card = 4
  · rw [hs,Nat.cast_ofNat]
    have hh := mul_le_mul_of_nonneg_right (u (count s) ((small s).trans hs.le)) (sq_nonneg ‖x s‖)
    linarith only [hh]
  simp [hx _ hs]

theorem budgets (x : Space) (hx : grade 4 x) (h : ‖x‖^2 = 1) :
    0 ≤ A x ∧ 0 ≤ B x ∧
    A x ≤ 5/4 + (11/12)*(4-S x) ∧ B x ≤ (15/8)*(4-S x) ∧
    B x + 2*A x ≤ 5/2 + (13/4)*(4-S x) ∧
    B x + 4*A x ≤ 5 + 5*(4-S x) := by
  have l := lin x hx h
  refine ⟨sum_nonneg (fun _ _ => sq_nonneg _), sum_nonneg (fun _ _ => sq_nonneg _), ?_, ?_, ?_, ?_⟩
  · simpa only [one_mul,zero_mul,add_zero] using l 1 0 (5/4) (11/12)
      (by intro k hk; interval_cases k <;> norm_num [U,T])
  · simpa only [zero_mul,one_mul,zero_add] using l 0 1 0 (15/8)
      (by intro k hk; interval_cases k <;> norm_num [U,T])
  · rw [add_comm]
    simpa only [one_mul] using l 2 1 (5/2) (13/4)
      (by intro k hk; interval_cases k <;> norm_num [U,T])
  · rw [add_comm]
    simpa only [one_mul] using l 4 1 5 5
      (by intro k hk; interval_cases k <;> norm_num [U,T])

end New91
