import FermionGeometry.Load16
import Mathlib.LinearAlgebra.Matrix.PosDef
/-! Density matrix checks. The partial trace is a positive Hermitian Gram matrix.
    The trace of its square is real and is the Hilbert-Schmidt norm squared. -/
noncomputable section
namespace Purity16
open Finset Equiv Function Fock16
open scoped ComplexOrder ComplexConjugate
set_option maxHeartbeats 4200000

theorem positive_density (ψ : State) (n : ℕ) : (gamma ψ n).PosSemidef := by
  let A : Matrix (First n) (Last n) ℂ := amp ψ n
  exact Matrix.posSemidef_self_mul_conjTranspose A

theorem density_checks (x : Fin 210 → ℂ) (unit : ∑ i, ‖x i‖^2 = 1) (n : ℕ) :
    let M := gamma (tensor (load x)) n
    M.PosSemidef ∧ M.IsHermitian ∧ M.trace = 1 := by
  have pos := positive_density (tensor (load x)) n
  have hn : normalized (tensor (load x)) :=
    (tensor_norm _ (load_grade x)).trans ((load_norm x).trans unit)
  exact ⟨pos,pos.isHermitian,trace_one hn n⟩

theorem trace_hs (ψ : State) (n : ℕ) :
    (gamma ψ n * gamma ψ n).trace =
      ((∑ i, ∑ j, ‖gamma ψ n i j‖^2 : ℝ) : ℂ) := by
  have h := (positive_density ψ n).isHermitian
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Complex.ofReal_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have e : gamma ψ n j i = conj (gamma ψ n i j) := (h.apply j i).symm
  rw [e,Complex.mul_conj,Complex.sq_norm]

theorem purity_real (ψ : State) (n : ℕ) :
    (purity ψ n : ℂ) = (gamma ψ n * gamma ψ n).trace := by
  rw [purity,trace_hs,Complex.ofReal_re]

theorem purity_nonneg (ψ : State) (n : ℕ) : 0 ≤ purity ψ n := by
  rw [purity,trace_hs,Complex.ofReal_re]
  positivity

theorem sorted_orient (x : Four) (hx : StrictMono x) : orient x = 1 := by
  have hw : supp x = {x 0,x 1,x 2,x 3} := by
    rw [supp,show (univ : Finset I) = {0,1,2,3} by decide]
    simp only [image_insert,image_singleton]
  have n0 : x 0 ∉ ({x 1,x 2,x 3} : Finset Orb) := by simp [hx.injective.eq_iff]
  have n1 : x 1 ∉ ({x 2,x 3} : Finset Orb) := by simp [hx.injective.eq_iff]
  have n2 : x 2 ∉ ({x 3} : Finset Orb) := by simp [hx.injective.eq_iff]
  have n3 : x 3 ∉ (∅ : Finset Orb) := by simp
  unfold orient word vac
  rw [mono_put n3,show insert (x 3) (∅ : Finset Orb) = {x 3} by simp,
    mono_put n2,mono_put n1,mono_put n0,hw,mono_at,if_pos rfl]
  simp [sg,hx.injective.eq_iff,hx.lt_iff_lt]

theorem sorted_amplitude (x : Fin 210 → ℂ) (i : Fin 210) :
    tensor (load x) (labels (numbering i)) = x i / (Real.sqrt 24 : ℂ) := by
  have h : StrictMono (labels (numbering i)) :=
    ((numbering i).val.orderEmbOfFin (numbering i).property).strictMono
  rw [tensor,sorted_orient _ h,one_mul,supp_labels,load_at,Equiv.symm_apply_apply]

end Purity16
