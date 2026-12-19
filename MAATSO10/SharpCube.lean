import MAATSO10.SharpWedge
/-! Remove the antisymmetric identity from the pair Gram matrix. Its squared
norm is 180 in ordered indices, or rank 45 after division by two. -/
noncomputable section
namespace MAAT.Cone
open Heavy
set_option maxHeartbeats 950000

def altId (i j : PairIx) : ℝ :=
  (if j = i then 1 else 0) - (if j = i.swap then 1 else 0)

lemma alt_row (f : PairIx → ℝ) (i : PairIx) :
    ∑ j, altId i j * f j = f i - f i.swap := by
  simp [altId,sub_mul,ite_mul,Finset.sum_sub_distrib]

lemma alt_mass : sqNorm altId = 180 := by
  have he (i : PairIx) : ∑ j, (altId i j)^2 = if i.1 = i.2 then 0 else (2:ℝ) := by
    simp_rw [pow_two]
    rw [alt_row (altId i)]
    rcases i with ⟨a,b⟩
    by_cases h : a = b
    · subst b; simp [altId]
    simp [altId,h,Ne.symm h]
    norm_num
  rw [sqNorm]
  simp_rw [he]
  rw [Fintype.sum_prod_type]
  have h (a : Axis) : ∑ b : Axis, (if a=b then (0:ℝ) else 2) = 18 := by
    have e (b : Axis) : (if a=b then (0:ℝ) else 2) = 2-(if a=b then 2 else 0) := by split <;> norm_num
    simp_rw [e,Finset.sum_sub_distrib]
    norm_num [Axis]
  simp only [h,Finset.sum_const,Finset.card_univ,Axis,Fintype.card_fin]
  norm_num

lemma alt_orth (Z : Four) : ∑ i, ∑ j, altId i j * Q Z i j = 0 := by
  apply Finset.sum_eq_zero
  rintro ⟨a,b⟩ _
  rw [alt_row (Q Z (a,b))]
  have hf : e Z a b a b = 0 := by
    linarith only [flip₂ Z a a b b,flip₁ Z a a b b]
  change e Z a b a b - e Z a b b a = 0
  linarith only [hf,flip₃ Z a b a b]

lemma alt_trace (Z : Four) : ∑ i, ∑ j, altId i j * gram (Q Z) i j = 48*N Z := by
  rw [N,show (48:ℝ)*(sqNorm (Q Z)/24) = 2*sqNorm (Q Z) by ring,sqNorm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [alt_row (gram (Q Z) i),gram,gram,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [show Q Z i.swap j = -Q Z i j from flip₁ _ _ _ _ _]
  ring

def centered (Z : Four) (i j : PairIx) :=
  gram (Q Z) i j - (4/15*N Z)*altId i j

lemma cent_norm (Z : Four) : sqNorm (centered Z) = 16*tr4 Z - 64/5*(N Z)^2 := by
  have h (i j : PairIx) : (centered Z i j)^2 = (gram (Q Z) i j)^2 -
      (8/15*N Z)*(altId i j*gram (Q Z) i j) + (4/15*N Z)^2*(altId i j)^2 := by
    unfold centered; ring
  have hm := alt_mass
  unfold sqNorm at hm
  rw [sqNorm]
  simp only [h,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,alt_trace,hm]
  unfold tr4 sqNorm
  ring

lemma cent_pair (Z : Four) : ∑ i, ∑ j, centered Z i j * Q Z i j = 8*C Z := by
  simp only [centered,sub_mul,mul_assoc,Finset.sum_sub_distrib,← Finset.mul_sum,alt_orth]
  unfold C
  ring

theorem cube_centered (Z : Four) : (C Z)^2 ≤ (156/5)*(N Z)^3 := by
  have cs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (PairIx × PairIx))
    (fun p => centered Z p.1 p.2) (fun p => Q Z p.1 p.2)
  rw [Fintype.sum_prod_type,cent_pair,
    Fintype.sum_prod_type (f := fun p : PairIx × PairIx => (centered Z p.1 p.2)^2),
    Fintype.sum_prod_type (f := fun p : PairIx × PairIx => (Q Z p.1 p.2)^2)] at cs
  change (8*C Z)^2 ≤ sqNorm (centered Z)*sqNorm (Q Z) at cs
  rw [cent_norm,show sqNorm (Q Z) = 24*N Z by rw [N]; ring] at cs
  have h4 : tr4 Z ≤ 6*(N Z)^2 := sub_nonneg.mp
    ((quartic_bounds Z).2.trans (quartic_bounds Z).1)
  linarith only [cs,mul_le_mul_of_nonneg_right h4 (nn Z)]

theorem cube_five59 (Z : Four) {d : ℝ} (hd : 0 ≤ d) (he : N Z = d^2) :
    |C Z| ≤ 5.59*d^3 := by
  have hc := cube_centered Z
  rw [he] at hc
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ 5.59*d^3)).mp
  rw [sq_abs]
  linarith only [hc,pow_nonneg hd 6]

end MAAT.Cone
