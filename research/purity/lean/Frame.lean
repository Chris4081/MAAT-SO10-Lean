import Rows
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
noncomputable section
namespace VPositive
open Module
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 4800000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem complete_pair (dim : finrank ℂ E = 4) (x y : E)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (xy : ⟪x,y⟫_ℂ = 0) :
    ∃ B : OrthonormalBasis (Fin 4) ℂ E, B 0 = x ∧ B 1 = y := by
  let I : Set (Fin 4) := {0,1}
  let v : Fin 4 → E := fun i => if i=0 then x else y
  have cases2 : ∀ i : I, (i : Fin 4) = 0 ∨ (i : Fin 4) = 1 := fun i => i.property
  have hon : Orthonormal ℂ (I.restrict v) := by
    constructor
    · intro i
      rcases cases2 i with a|a <;> simp [Set.restrict,v,a,hx,hy]
    · intro i j h
      have ne : (i : Fin 4) ≠ (j : Fin 4) := fun h' => h (Subtype.ext h')
      have yx := inner_eq_zero_symm.mp xy
      rcases cases2 i with a|a <;> rcases cases2 j with b|b <;>
        simp_all only [Set.restrict,v,ite_true,ite_false,one_ne_zero,
          ne_eq, not_true_eq_false]
  obtain ⟨B,hB⟩ := hon.exists_orthonormalBasis_extension_of_card_eq (by simpa using dim)
  exact ⟨B, by simpa [v] using hB 0 (by simp [I]), by simpa [v] using hB 1 (by simp [I])⟩

-- Unitary two-plane splitting of a complex alternating bilinear form.
theorem frame (dim : finrank ℂ E = 4) (Q : E →ₗ[ℂ] E →ₗ[ℂ] ℂ)
    (skew : ∀ x y, Q x y = -Q y x) :
    ∃ B : OrthonormalBasis (Fin 4) ℂ E,
      Q (B 0) (B 2)=0 ∧ Q (B 0) (B 3)=0 ∧ Q (B 1) (B 2)=0 ∧ Q (B 1) (B 3)=0 := by
  letI : CompleteSpace E := FiniteDimensional.complete ℂ E
  let T : E →ₗ⋆[ℂ] E := (InnerProductSpace.toDual ℂ E).symm.toLinearEquiv.toLinearMap.comp
    (LinearMap.toContinuousLinearMap.toLinearMap.comp Q)
  have repr : ∀ x y, ⟪T x,y⟫_ℂ = Q x y := by
    intro x y
    have h := (InnerProductSpace.toDual ℂ E).apply_symm_apply
      (LinearMap.toContinuousLinearMap (Q x))
    exact congrArg (fun z : E →L[ℂ] ℂ => z y) h
  let A : E →ₗ[ℂ] E := T.comp T
  have herm : A.IsSymmetric := by
    intro x y
    change ⟪T (T x),y⟫_ℂ = ⟪x,T (T y)⟫_ℂ
    rw [repr,skew,← repr,← inner_conj_symm (𝕜 := ℂ) x (T (T y)),
      repr (T y) x,skew (T y) x,← repr x (T y),map_neg,inner_conj_symm]
  let V := herm.eigenvectorBasis dim
  by_cases zero : ∀ i, T (V i) = 0
  · exact ⟨V,by simp [← repr,zero]⟩
  push Not at zero
  obtain ⟨i,hi⟩ := zero
  let x := V i
  have hx : ‖x‖=1 := V.orthonormal.1 i
  have nz : ‖T x‖ ≠ 0 := norm_ne_zero_iff.mpr hi
  let r : ℂ := (↑‖T x‖ : ℂ)⁻¹
  let y := r • T x
  have hy : ‖y‖=1 := by
    unfold y r
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
    exact inv_mul_cancel₀ nz
  have xx : Q x x = 0 := by
    have h := skew x x
    linear_combination (norm := ring) h / 2
  have xy : ⟪x,y⟫_ℂ=0 := by
    apply inner_eq_zero_symm.mp
    rw [show y=r • T x from rfl,inner_smul_left,repr,xx,mul_zero]
  obtain ⟨B,bx,by'⟩ := complete_pair dim x y hx hy xy
  have eig : T (T x) = (↑(herm.eigenvalues dim i) : ℂ) • x :=
    herm.apply_eigenvectorBasis dim i
  have aux (j : Fin 4) (h0 : (0 : Fin 4) ≠ j) (h1 : (1 : Fin 4) ≠ j) :
      Q (B 0) (B j)=0 ∧ Q (B 1) (B j)=0 := by
    have h : ⟪B 0,B j⟫_ℂ = 0 := B.orthonormal.2 h0
    have k : ⟪B 1,B j⟫_ℂ = 0 := B.orthonormal.2 h1
    rw [bx] at h
    rw [by',show y=r • T x from rfl,inner_smul_left] at k
    have rn : r ≠ 0 := inv_ne_zero (by exact_mod_cast nz)
    have w : ⟪T x,B j⟫_ℂ = 0 := (mul_eq_zero.mp k).resolve_left (by simp [rn])
    rw [bx,by',← repr,w,← repr,show y=r • T x from rfl,map_smulₛₗ,eig,
      inner_smul_left,inner_smul_left,h,mul_zero,mul_zero]
    exact ⟨rfl,rfl⟩
  have j := aux 2 (by decide) (by decide)
  have l := aux 3 (by decide) (by decide)
  exact ⟨B,j.1,l.1,j.2,l.2⟩
#print axioms complete_pair
#print axioms frame
end VPositive
