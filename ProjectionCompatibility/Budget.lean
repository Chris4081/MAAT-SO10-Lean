import ProjectionCompatibility.Signs
/-! Jensen for the value and all transverse row coordinates on one fixed
frame. The finite index I may be a product of rows and complement axes. -/
namespace PCT.FixedD
open Finset PCT.Profil
variable {E J I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype I] [Fintype J]

theorem square_average (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1)
    (v : J → E) : ‖∑ j, w j • v j‖^2 ≤ ∑ j, w j * ‖v j‖^2 := by
  let m := ∑ j, w j * ‖v j‖
  have hh : ‖∑ j, w j • v j‖ ≤ m := by
    apply (norm_sum_le _ _).trans
    exact le_of_eq (sum_congr rfl fun j _ => by rw [norm_smul,Real.norm_of_nonneg (hw j)])
  apply (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans
  have h : 0 ≤ ∑ j, w j*(‖v j‖-m)^2 :=
    sum_nonneg (fun j _ => mul_nonneg (hw j) (sq_nonneg _))
  have eq (j : J) : w j*(‖v j‖-m)^2 = w j*‖v j‖^2-2*m*(w j*‖v j‖)+m^2*w j := by ring
  simp_rw [eq] at h
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,hs] at h
  unfold m at *
  linarith

theorem transverse_budget (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1)
    (v : J → E) (L : J → I → E)
    (hb : ∀ j, 2*‖v j‖^2 + ∑ i, ‖L j i‖^2 ≤ 2) :
    2*‖∑ j, w j • v j‖^2 + ∑ i, ‖∑ j, w j • L j i‖^2 ≤ 2 := by
  have h1 := square_average w hw hs v
  have h2 := sum_le_sum (s:=univ) (fun i _ => square_average w hw hs (fun j => L j i))
  have h3 : ∑ j, w j*(2*‖v j‖^2+∑ i, ‖L j i‖^2) ≤ 2 := by
    apply (sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hb j) (hw j))).trans
    rw [← sum_mul,hs,one_mul]
  simp only [mul_add,mul_sum,sum_add_distrib] at h3
  rw [sum_comm (f:=fun i j => w j * ‖L j i‖^2)] at h2
  have he (j : J) : w j * (2 * ‖v j‖^2) = 2 * (w j * ‖v j‖^2) := by ring
  simp_rw [he] at h3
  rw [← mul_sum] at h3
  linarith only [h1,h2,h3]

/-- The mixture identity for arbitrary vector-valued minor data, e.g.
the value and all formal partial derivatives. Determinant expansion is external. -/
theorem signed_sum [DecidableEq I] (v : I → ℝ) (A : Finset I) {t : ℝ} (ht : 0 < t)
    (ha : ∀ i ∈ A, t ≤ v i) (B : Finset (Finset I)) (hs : ∀ S ∈ B, S.card = A.card)
    (M : Finset I → E) :
    (∏ i ∈ A, v i) •
      (∑ e : I → Bool, wt (fun i => v i/t) A e •
        ((∏ i ∈ A, sign (e i)) • ∑ S ∈ B, (∏ i ∈ S, sign (e i)) • M S)) =
    ∑ S ∈ B, (∏ i ∈ S, v i) • M S := by
  simp only [smul_sum,smul_smul]
  rw [sum_comm]
  apply sum_congr rfl
  intro S hS
  rw [← sum_smul]
  congr 1
  simp_rw [← mul_assoc]
  have h := normalized_signs v A S ht ha (hs S hS)
  rw [← h,mul_comm _ (∏ i ∈ A, v i),mul_sum]
  apply sum_congr rfl
  intro e _
  ring
end PCT.FixedD
