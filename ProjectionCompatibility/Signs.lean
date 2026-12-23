import Mathlib
/-! Average signs in the exterior-power expansion. Input u equals the pair
strengths divided by the r-th largest one, A is a set of top r indices. -/
namespace PCT.Profil
open Finset
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

def sign (b : Bool) : ℝ := if b then 1 else -1
def prob (t : ℝ) (b : Bool) : ℝ := (1+sign b*t)/2
def bias (u : I → ℝ) (A : Finset I) (i : I) := if i ∈ A then 1/u i else u i
def wt (u : I → ℝ) (A : Finset I) (e : I → Bool) : ℝ :=
  ∏ i, prob (bias u A i) (e i)

theorem wt_nonneg (u : I → ℝ) (A : Finset I)
    (hu : ∀ i, 0 ≤ u i) (ha : ∀ i ∈ A, 1 ≤ u i)
    (hb : ∀ i ∉ A, u i ≤ 1) (e : I → Bool) : 0 ≤ wt u A e := by
  apply prod_nonneg
  intro i _
  have h : bias u A i ∈ Set.Icc (0:ℝ) 1 := by
    unfold bias
    split
    · rename_i h
      exact ⟨one_div_nonneg.mpr (hu i), (div_le_one (lt_of_lt_of_le zero_lt_one (ha i h))).mpr (ha i h)⟩
    · exact ⟨hu i,hb i (by assumption)⟩
  cases e i <;> simp [prob,sign] <;> linarith [h.1,h.2]

theorem wt_sum (u : I → ℝ) (A : Finset I) : ∑ e, wt u A e = 1 := by
  unfold wt
  rw [← Fintype.prod_sum (κ := fun _ : I => Bool) (fun i b => prob (bias u A i) b)]
  apply prod_eq_one
  intro i _
  rw [Fintype.sum_bool]
  simp [prob,sign]; ring

theorem signs (u : I → ℝ) (A S : Finset I) (ha : ∀ i ∈ A, 1 ≤ u i) :
    (∑ e : I → Bool, wt u A e * (∏ i ∈ A, sign (e i)) * ∏ i ∈ S, sign (e i)) *
      ∏ i ∈ A, u i = ∏ i ∈ S, u i := by
  let f (i : I) (b : Bool) := prob (bias u A i) b *
    (if i ∈ A then sign b else 1) * (if i ∈ S then sign b else 1)
  have he (e : I → Bool) :
      wt u A e * (∏ i ∈ A, sign (e i)) * (∏ i ∈ S, sign (e i)) = ∏ i, f i (e i) := by
    unfold f
    simp only [prod_mul_distrib,prod_ite_mem,univ_inter,wt]
  simp_rw [he]
  have hw (B : Finset I) : ∏ i ∈ B, u i = ∏ i, if i ∈ B then u i else 1 := by
    rw [prod_ite_mem,univ_inter]
  rw [← Fintype.prod_sum (κ := fun _ : I => Bool) f,hw A,hw S,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  by_cases hi : i ∈ A
  · have hh : 0 < u i := lt_of_lt_of_le zero_lt_one (ha i hi)
    by_cases hj : i ∈ S <;> simp [f,prob,sign,bias,hi,hj] <;> field_simp <;> ring
  · by_cases hj : i ∈ S <;> simp [f,prob,sign,bias,hi,hj] <;> ring

theorem normalized_signs (v : I → ℝ) (A S : Finset I) {t : ℝ} (ht : 0 < t)
    (ha : ∀ i ∈ A, t ≤ v i) (hs : S.card = A.card) :
    (∑ e : I → Bool, wt (fun i => v i/t) A e * (∏ i ∈ A, sign (e i)) *
       ∏ i ∈ S, sign (e i)) * ∏ i ∈ A, v i = ∏ i ∈ S, v i := by
  have hh := signs (fun i => v i/t) A S (fun i hi => (one_le_div ht).mpr (ha i hi))
  rw [prod_div_distrib,prod_div_distrib,prod_const,prod_const,hs,← mul_div_assoc] at hh
  exact (div_left_inj' (pow_ne_zero _ ht.ne')).mp hh
end
end PCT.Profil
