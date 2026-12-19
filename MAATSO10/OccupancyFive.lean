import MAATSO10.FiveRotation

/-! The leading 3 and 5 eigenvalues satisfy two separate inequalities
in terms of a common global comass. -/
noncomputable section
namespace MAAT.Cone
open Fock
open scoped Matrix
set_option maxHeartbeats 2400000

lemma four_entry_mass (Y : Four) (i j k l : Axis)
    (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l) :
    (e Y i j k l)^2 = br (mask l (mask k (mask j (mask i (amp0 Y))))) (amp0 Y) := by
  have hh : (e Y i j k l)^2 = en (amp4 Y i j k l) := by
    rw [amp4,en,br_empty,pow_two]
  rw [hh,← amp3_down,← amp2_down,← amp1_down,← amp0_down,en,
    adj,br_flip,adj,br_flip,adj,br_flip,adj,mask_one,mask_move kl,mask_one,
    mask_move jl,mask_move jk,mask_one,mask_move il,mask_move ik,mask_move ij,mask_one]

lemma first_three (Y : Four) :
    T Y 0 0 + T Y 1 1 + T Y 2 2 ≤ 2*N Y+en (amp3 Y 0 1 2) := by
  rw [one_mass,one_mass,one_mass,← amp_norm,
    three_mass Y (i:=0) (j:=1) (k:=2) (by decide) (by decide) (by decide)]
  simp only [en,br,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  by_cases h0 : (0:Axis) ∈ s <;> by_cases h1 : (1:Axis) ∈ s <;>
    by_cases h2 : (2:Axis) ∈ s <;>
    simp [mask,h0,h1,h2] <;> linarith only [sq_nonneg (amp0 Y s)]

lemma first_five (Y : Four) :
    T Y 0 0 + T Y 1 1 + T Y 2 2 + T Y 3 3 + T Y 4 4 ≤ 3*N Y+mass5 Y := by
  rw [one_mass,one_mass,one_mass,one_mass,one_mass,← amp_norm,mass5,
    four_entry_mass Y 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    four_entry_mass Y 0 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    four_entry_mass Y 0 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    four_entry_mass Y 0 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    four_entry_mass Y 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [en,br,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  by_cases h0 : (0:Axis) ∈ s <;> by_cases h1 : (1:Axis) ∈ s <;>
    by_cases h2 : (2:Axis) ∈ s <;> by_cases h3 : (3:Axis) ∈ s <;>
    by_cases h4 : (4:Axis) ∈ s <;>
    simp [mask,h0,h1,h2,h3,h4] <;> linarith only [sq_nonneg (amp0 Y s)]

theorem spectrum_caps {X : Four} (h : Nearest 1 X (X₀ 1)) {g : Rotation}
    (hg : g*gᵀ = 1) {t : Axis → ℝ} (he : TM (changeAxes g X) = Matrix.diagonal t) :
    t 0 + t 1 + t 2 ≤ 2*N X+(X first)^2 ∧
    t 0 + t 1 + t 2 + t 3 + t 4 ≤ 3*N X+(X first)^2 := by
  have h1 := first_three (changeAxes g X)
  have h2 := first_five (changeAxes g X)
  have hh (i : Axis) : T (changeAxes g X) i i = t i := by
    change TM (changeAxes g X) i i = _
    rw [he,Matrix.diagonal_apply_eq]
  simp only [hh,oN g hg] at h1 h2
  have h3 := triple_bound h hg (Equiv.refl _)
  simp only [Equiv.refl_apply] at h3
  exact ⟨h1.trans (add_le_add_left h3 _),h2.trans (add_le_add_left (mass5_le h hg) _)⟩

end MAAT.Cone
