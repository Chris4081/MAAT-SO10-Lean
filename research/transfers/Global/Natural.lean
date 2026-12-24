import FermionGeometry.Cut16
import Mathlib.LinearAlgebra.Matrix.Spectrum

/-! Natural orbitals of an ordered four-fermion tensor. The same unitary acts
    on all four slots. The one-particle matrix has trace one, so the ten
    occupations have sum four. -/
noncomputable section
namespace NaturalOrbitals
open Matrix Finset Purity16 Unitary16 Paper16
open scoped ComplexConjugate ComplexOrder
set_option maxHeartbeats 3600000

abbrev S := {i : I // i.val < 1}
abbrev T := {i : I // ¬ i.val < 1}

def slot : Orb ≃ First 1 where
  toFun := fun i _ => i
  invFun := fun f => f ⟨0,by decide⟩
  left_inv := fun _ => rfl
  right_inv := by
    intro f
    funext j
    have e : j = ⟨0,by decide⟩ := Subtype.ext (Fin.ext (by have := j.property; change _ = 0; omega))
    subst j
    rfl

def rho (ψ : State) : Matrix Orb Orb ℂ := (gamma ψ 1).submatrix slot slot
def B (ψ : State) : Matrix Orb (Last 1) ℂ := Matrix.of fun i k => amp ψ 1 (slot i) k
def t (x : Input) (i : Orb) := 4 * (rho (tensor (load x)) i i).re

theorem rho_eq (ψ : State) : rho ψ = B ψ * (B ψ)ᴴ := by
  ext i j
  simp only [rho, submatrix_apply, gamma, Matrix.mul_apply, conjTranspose_apply, B, of_apply,
    Complex.star_def]

theorem split_kernel (U : Matrix Orb Orb ℂ) (i j : Orb) (k l : Last 1) :
    (∏ a : I, U ((cut 1).symm (slot i,k) a) ((cut 1).symm (slot j,l) a)) =
      U i j * ∏ a : T, U (k a) (l a) := by
  letI : Unique S :=
    ⟨⟨⟨0,by decide⟩⟩,fun a => Subtype.ext (Fin.ext (by have := a.property; change _ = 0; omega))⟩
  have left (i : Orb) (k : Last 1) (a : S) :
      (cut 1).symm (slot i,k) a.val = i :=
    congrFun (congrArg Prod.fst ((cut 1).apply_symm_apply (slot i,k))) a
  have right (i : Orb) (k : Last 1) (a : T) :
      (cut 1).symm (slot i,k) a.val = k a :=
    congrFun (congrArg Prod.snd ((cut 1).apply_symm_apply (slot i,k))) a
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun a : I => a.val < 1), Fintype.prod_unique]
  simp only [left,right]

/-- First-slot multiplication and the independent tensor action on the traced slots. -/
theorem split_act (U : Matrix Orb Orb ℂ) (ψ : State) (i : Orb) (k : Last 1) :
    B (act U ψ) i k = act U ((U * B ψ) i) k := by
  change act U ψ ((cut 1).symm (slot i,k)) = _
  rw [act,← (cut 1).symm.sum_comp,Fintype.sum_prod_type,← slot.sum_comp,sum_comm,act]
  apply sum_congr rfl
  intro l _
  rw [Matrix.mul_apply, Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  rw [split_kernel]
  change U i j * _ * B ψ j l = _
  ring

theorem covariance (U : Matrix Orb Orb ℂ) (hu : Unitary U) (ψ : State) :
    rho (act U ψ) = U * rho ψ * Uᴴ := by
  rw [rho_eq, rho_eq ψ, ← Matrix.mul_assoc, Matrix.mul_assoc (U * B ψ), ← conjTranspose_mul]
  ext i j
  simp only [Matrix.mul_apply,conjTranspose_apply,split_act,Complex.star_def]
  simpa only [mul_comm] using iso U hu ((U * B ψ) j) ((U * B ψ) i)

theorem sorted_diagonal (ψ : State) :
    ∃ (U : Matrix Orb Orb ℂ) (d : Orb → ℝ), Unitary U ∧ Antitone d ∧
      (∀ i, 0 ≤ d i) ∧ rho (act U ψ) = diagonal (fun i => (d i : ℂ)) := by
  have pos : (rho ψ).PosSemidef := (positive_density ψ 1).submatrix slot
  let V : Matrix Orb Orb ℂ := pos.isHermitian.eigenvectorUnitary
  let a := pos.isHermitian.eigenvalues
  let e := Tuple.sort (fun i => -a i)
  let U := Vᴴ.submatrix e id
  have hv : V * Vᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp pos.isHermitian.eigenvectorUnitary.2
  have hu : Unitary U := by
    have hh : Uᴴ * U = 1 := by
      unfold U
      rw [conjTranspose_submatrix, conjTranspose_conjTranspose,submatrix_mul_equiv,hv]
      rfl
    intro i j
    rw [← Matrix.one_apply (α:=ℂ), ← hh]
    rfl
  refine ⟨U,fun i => a (e i),hu,?_,fun i => pos.eigenvalues_nonneg _,?_⟩
  · intro i j hij
    exact neg_le_neg_iff.mp (Tuple.monotone_sort (fun k => -a k) hij)
  rw [covariance _ hu]
  have diag : Vᴴ * rho ψ * V = diagonal (fun i => (a i : ℂ)) :=
    pos.isHermitian.star_mul_self_mul_eq_diagonal
  unfold U
  rw [conjTranspose_submatrix, conjTranspose_conjTranspose]
  change Vᴴ.submatrix e (Equiv.refl Orb) *
    (rho ψ).submatrix (Equiv.refl Orb) (Equiv.refl Orb) * V.submatrix (Equiv.refl Orb) e = _
  rw [submatrix_mul_equiv,submatrix_mul_equiv,diag,submatrix_diagonal_equiv]
  rfl

theorem t_eq (x : Input) (i : Orb) :
    t x i = 4 * (gamma (tensor (load x)) 1 (fun _ => i) (fun _ => i)).re := by
  unfold t rho
  rw [submatrix_apply]
  rfl

theorem rho_trace (ψ : State) : (rho ψ).trace = (gamma ψ 1).trace :=
  slot.sum_comp (fun i => gamma ψ 1 i i)

theorem rho_sq_trace (ψ : State) :
    (rho ψ * rho ψ).trace = (gamma ψ 1 * gamma ψ 1).trace := by
  unfold rho
  rw [submatrix_mul_equiv]
  exact slot.sum_comp (fun i => (gamma ψ 1 * gamma ψ 1) i i)

theorem t_sum (x : Input) (unit : ∑ i, ‖x i‖^2 = 1) : ∑ i, t x i = 4 := by
  have hh := (density_checks x unit 1).2.2
  rw [← rho_trace] at hh
  unfold t
  rw [← Finset.mul_sum, ← Complex.re_sum, show ∑ i, rho (tensor (load x)) i i = 1 from hh]
  norm_num

theorem t_sq (x : Input) (d : Orb → ℝ)
    (diag : rho (tensor (load x)) = diagonal (fun i => (d i : ℂ))) :
    ∑ i, t x i ^ 2 = 16 * P₁ x := by
  unfold P₁ p₁ purity t
  rw [← rho_sq_trace, diag, diagonal_mul_diagonal, trace_diagonal, Complex.re_sum,
    Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [diagonal_apply_eq, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im]
  ring

/-- All four tensor slots undergo one and the same rotation. The sorted
    occupations retain both prescribed moments, including at ties and zeros. -/
theorem exists_rotation (x : Input) (unit : ∑ i, ‖x i‖^2 = 1) :
    ∃ U : Orbit16.Matrix10, Unitary U ∧ Antitone (t (Cut16.move U x)) ∧
      (∀ i, 0 ≤ t (Cut16.move U x) i) ∧ (∑ i, t (Cut16.move U x) i) = 4 ∧
      (∑ i, t (Cut16.move U x) i ^ 2) = 16 * P₁ x ∧
      (∀ i j : Orb, i ≠ j →
        gamma (tensor (load (Cut16.move U x))) 1 (fun _ => i) (fun _ => j) = 0) := by
  obtain ⟨U,d,hu,hd,h0,diag⟩ := sorted_diagonal (tensor (load x))
  rw [← Cut16.transform U x] at diag
  have te (i : Orb) : t (Cut16.move U x) i = 4 * d i := by
    rw [t,diag,diagonal_apply_eq,Complex.ofReal_re]
  refine ⟨U,hu,?_,?_,t_sum _ ((Cut16.norm_preserved U hu x).trans unit),?_,?_⟩
  · intro i j hij
    rw [te,te]
    exact mul_le_mul_of_nonneg_left (hd hij) (by norm_num)
  · intro i
    rw [te]
    exact mul_nonneg (by norm_num) (h0 i)
  · rw [t_sq _ d diag, (Cut16.unchanged U hu x).1]
  · intro i j hij
    change rho (tensor (load (Cut16.move U x))) i j = _
    rw [diag,diagonal_apply_ne _ hij]

#print axioms covariance
#print axioms sorted_diagonal
#print axioms exists_rotation
end NaturalOrbitals
