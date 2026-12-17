import MAATSO10.Change
import Mathlib.LinearAlgebra.Matrix.Spectrum
noncomputable section
namespace MAAT
open Matrix
open scoped Matrix

theorem ordered_axes (X : Four) : ∃ g : Rotation, g*gᵀ = 1 ∧
    ∃ t : Axis → ℝ, Antitone t ∧ TM (changeAxes g X) = Matrix.diagonal t := by
  have hh : (TM X).IsHermitian := by
    change (TM X)ᴴ = TM X
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j; exact TM_symm X i j
  let U : Rotation := hh.eigenvectorUnitary
  have hU : Uᵀ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial] using
      unitary.coe_star_mul_self hh.eigenvectorUnitary
  have hD : Uᵀ * TM X * U = Matrix.diagonal hh.eigenvalues := by
    simpa [U,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial] using
      hh.star_mul_self_mul_eq_diagonal
  let a : Axis ≃o Fin (Fintype.card Axis) := Fin.castOrderIso (Fintype.card_fin 10).symm
  let b : Fin (Fintype.card Axis) ≃ Axis := Fintype.equivOfCardEq (Fintype.card_fin _)
  let r := a.toEquiv.trans b
  let g : Rotation := U.submatrix id r
  have hg : g*gᵀ = 1 := by
    apply Matrix.mul_eq_one_comm.mp
    change Uᵀ.submatrix r id * U.submatrix id r = _
    rw [← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,hU]
    ext i j
    simp [Matrix.one_apply]
  refine ⟨g,hg,hh.eigenvalues ∘ r,?_,?_⟩
  · have eq : hh.eigenvalues ∘ r = hh.eigenvalues₀ ∘ a := by
      funext i
      change hh.eigenvalues₀ (b.symm (b (a i))) = _
      rw [Equiv.symm_apply_apply]; rfl
    rw [eq]
    exact hh.eigenvalues₀_antitone.comp_monotone a.monotone
  · rw [change_T _ hg,← Matrix.submatrix_diagonal_equiv,← hD,
      Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
      Matrix.submatrix_mul _ _ _ id _ Function.bijective_id]
    rfl

theorem contraction_diagonal (X : Four) (i : Axis) : 0 ≤ T X i i ∧ T X i i ≤ N X := by
  have hm : 6*T X i i = ∑ b, ∑ c, ∑ d, (e X i b c d)^2 := by
    simp only [T,gram,slices,Fintype.sum_prod_type,pow_two]; ring
  have hc := contraction_bound (e_alt X) (Pi.single i 1)
  have he : lenSq (Pi.single i 1 : Vec) = 1 := by simp [lenSq,Pi.single_apply,ite_pow]
  rw [he,norm_ordered] at hc
  simp [sqA,contraction,Pi.single_apply] at hc
  constructor
  · have hh : 0 ≤ (∑ b, ∑ c, ∑ d, (e X i b c d)^2) := by positivity
    linarith
  · linarith

theorem diagonal_defect {X : Four} {t : Axis → ℝ} (h : TM X = Matrix.diagonal t) :
    (∑ i, t i) = 4*N X ∧ D X = ∑ i, t i * (N X - t i) := by
  have hh := trace_TM X
  rw [h,Matrix.trace_diagonal] at hh
  refine ⟨hh,?_⟩
  rw [D,← trace_TM2,h,Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal]
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hh]
  ring

theorem diagonal_bounds {X : Four} {t : Axis → ℝ} (h : TM X = Matrix.diagonal t) (i : Axis) :
    0 ≤ t i ∧ t i ≤ N X := by
  have h' : T X i i = t i := by
    change TM X i i = _
    rw [h,Matrix.diagonal_apply_eq]
  rw [← h']
  exact contraction_diagonal _ _

theorem zero_tail {X : Four} {t : Axis → ℝ} (h : TM X = Matrix.diagonal t)
    (ht : Antitone t) (hd : D X = 0) (hn : 0 < N X) (i : Axis) (hi : 4 ≤ i.val) :
    t i = 0 := by
  obtain ⟨s,e⟩ := diagonal_defect h
  have pos (j : Axis) := diagonal_bounds h j
  have hz : t i * (N X-t i) = 0 := by
    rw [hd] at e
    exact (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => mul_nonneg (pos j).1 (sub_nonneg.mpr (pos j).2))).mp e.symm i (Finset.mem_univ _)
  rcases mul_eq_zero.mp hz with h₀|h₁
  · exact h₀
  · have lo (j : Axis) (hj : j.val ≤ 4) : N X ≤ t j :=
      (sub_eq_zero.mp h₁).le.trans (ht (show j ≤ i from Fin.le_def.mpr (le_trans hj hi)))
    have low : 5*N X ≤ ∑ j ∈ ({0,1,2,3,4} : Finset Axis), t j := by
      have hh := Finset.sum_le_sum (s := ({0,1,2,3,4} : Finset Axis)) (f := fun _ => N X)
        (g := t) (fun j hj => lo j (by simp at hj; rcases hj with rfl|rfl|rfl|rfl|rfl <;> decide))
      simpa [show ({0,1,2,3,4} : Finset Axis).card = 5 by decide] using hh
    have le := low.trans (Finset.sum_le_univ_sum_of_nonneg (fun j => (pos j).1))
    linarith
end MAAT
