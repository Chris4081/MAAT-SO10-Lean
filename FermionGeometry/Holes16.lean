import FermionGeometry.Grade16
import FermionGeometry.CFCore16
import FermionGeometry.Spec16
noncomputable section
namespace Holes16
open Fock16 CF16
open scoped InnerProductSpace
set_option maxHeartbeats 4200000
abbrev Out := V (Fin 6)
abbrev Ext := H (Fin 6)
variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U] [FiniteDimensional ℂ U]

theorem budget (A : OrthonormalBasis Spec16.Six ℂ Out)
    (X : Ext) (hx : grade 4 X) :
    ∑ i : Fin 4, ‖create (A (.inl i)) X‖^2 ≤ 2*‖X‖^2 := by
  have t := trace_basis X hx A
  rw [Fintype.sum_sum_type] at t
  norm_num at t
  linarith only [t,sq_nonneg ‖create (A (.inr 0)) X‖,sq_nonneg ‖create (A (.inr 1)) X‖]

theorem weights (l m : Fin 4 → ℝ) (X : ℝ)
    (dec : Antitone l) (ln : ∀ i, 0 ≤ l i) (mn : ∀ i, 0 ≤ m i)
    (mx : ∀ i, m i ≤ X) (s : ∑ i, m i ≤ 2*X) :
    ∑ i, l i * m i ≤ (l 0 + l 1)*X := by
  rw [Fin.sum_univ_four] at s ⊢
  linarith only [mul_le_mul_of_nonneg_left s (ln 1),
    mul_le_mul_of_nonneg_left (mx 0) (sub_nonneg.mpr (dec (show (0:Fin 4) ≤ 1 by decide))),
    mul_le_mul_of_nonneg_right (dec (show (1:Fin 4) ≤ 2 by decide)) (mn 2),
    mul_le_mul_of_nonneg_right (dec (show (1:Fin 4) ≤ 3 by decide)) (mn 3)]

theorem frame (B : Basis4 U) (J : U →ₗ[ℂ] Out) (one : mass B J = 1) :
    ∃ D : Basis4 U, 0.5 ≤ top D J ∧ top D J ≤ 1 ∧
      ∀ X : Ext, grade 4 X → ∑ i, ‖create (J (B i)) X‖^2 ≤ top D J * ‖X‖^2 := by
  obtain ⟨D,A,l,_,coord,dec,_⟩ := Spec16.rectangular
    (by simpa using Module.finrank_eq_card_basis B.toBasis) (by simp [Out,V]) J
  have h := (mass_inv D B J).trans one
  unfold mass at h
  rw [Fin.sum_univ_four] at h
  refine ⟨D,?_,?_,?_⟩
  · unfold top
    linarith only [h,dec (show (0:Fin 4) ≤ 2 by decide),dec (show (1:Fin 4) ≤ 3 by decide)]
  · unfold top
    linarith only [h,sq_nonneg ‖J (D 2)‖,sq_nonneg ‖J (D 3)‖]
  · intro X hx
    let T := (Fock16.C.flip X).comp J
    change mass B T ≤ _
    rw [mass_inv B D T]
    let m (i : Fin 4) := ‖create (A (.inl i)) X‖^2
    have eq (i : Fin 4) : ‖T (D i)‖^2 = ‖J (D i)‖^2*m i := by
      change ‖Fock16.C (J (D i)) X‖^2 = _
      rw [coord,map_smul,LinearMap.smul_apply,norm_smul,norm_smul,A.orthonormal.1,mul_one,mul_pow]
      rfl
    have qm (i : Fin 4) : m i ≤ ‖X‖^2 := by
      have c := Fock16.bound (A (.inl i)) X
      rw [A.orthonormal.1,one_mul] at c
      exact pow_le_pow_left₀ (norm_nonneg _) c 2
    unfold mass
    simp_rw [eq]
    exact weights _ m _ dec (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) qm (budget A X hx)

end Holes16
