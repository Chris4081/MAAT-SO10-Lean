import Orbit89.Action

/- The scalar ambiguity in the matrix normal form belongs to the actual
   orbital action. An orbital phase acts on a four-fermion state by its
   fourth power, so removing the phase requires a fourth root. -/
noncomputable section
namespace Orbit89
open Finset Purity16 Orbit16 Paper16
open scoped ComplexConjugate Matrix
set_option maxHeartbeats 3200000

def scalarMatrix (z : ℂ) : Matrix10 := fun i j => if i = j then z else 0

theorem scalar_unitary (z : ℂ) (hz : ‖z‖ = 1) :
    Unitary16.Unitary (scalarMatrix z) := by
  intro i j
  rw [sum_eq_single i]
  · simp [scalarMatrix,Complex.conj_mul',hz]
  · intro k _ h
    simp [scalarMatrix,h]
  · simp

theorem act_scalar (z : ℂ) (ψ : State) (v : Four) :
    Unitary16.act (scalarMatrix z) ψ v = z ^ 4 * ψ v := by
  rw [Unitary16.act,sum_eq_single v]
  · simp [scalarMatrix,I]
  · intro w _ ne
    obtain ⟨i,hi⟩ : ∃ i, v i ≠ w i := not_forall.mp (fun h => ne (funext h).symm)
    rw [prod_eq_zero (mem_univ i) (show scalarMatrix z (v i) (w i) = 0 from if_neg hi),zero_mul]
  · simp

theorem scalar_phase (x y : Input) (a : ℂ) (ha : ‖a‖ = 1) (e : load x = a • load y) :
    ∃ U : Matrix10, Unitary16.Unitary U ∧ Cut16.move U x = y := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq a⁻¹ (show 0 < 4 by decide)
  have h : ‖z‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg z) zero_le_one (show 4 ≠ 0 by decide)).mp
    rw [← norm_pow,hz,norm_inv,ha,inv_one,one_pow]
  have ne : a ≠ 0 := by intro imp; simp [imp] at ha
  have act : Unitary16.act (scalarMatrix z) (tensor (load x)) = tensor (load y) := by
    funext v
    rw [act_scalar,hz,e,tensor,tensor,PiLp.smul_apply,smul_eq_mul]
    rw [mul_left_comm (orient v) a, mul_div_assoc, inv_mul_cancel_left₀ ne]
  refine ⟨_,scalar_unitary z h,?_⟩
  rw [Cut16.move,act,compress_tensor]

theorem undo (U : Matrix10) (hu : Unitary16.Unitary U) :
    ∃ V : Matrix10, Unitary16.Unitary V ∧ ∀ x : Input, Cut16.move V (Cut16.move U x) = x := by
  let V : Matrix10 := (Matrix.of U)ᴴ
  have unit : (Matrix.of U)ᴴ * Matrix.of U = 1 := by
    ext i j
    rw [Matrix.one_apply]
    exact hu i j
  have hv : Unitary16.Unitary V := by
    have q : (Matrix.of V)ᴴ * Matrix.of V = 1 := by
      change ((Matrix.of U)ᴴ)ᴴ * (Matrix.of U)ᴴ = 1
      rw [Matrix.conjTranspose_conjTranspose,Matrix.mul_eq_one_comm.mp unit]
    intro i j
    rw [← Matrix.one_apply (α:=ℂ), ← q]
    rfl
  have eq : comp V U = scalarMatrix 1 := by
    funext i j
    change ((Matrix.of U)ᴴ * Matrix.of U) i j = _
    rw [unit,Matrix.one_apply];rfl
  refine ⟨V,hv,fun x => ?_⟩
  have act : Unitary16.act (scalarMatrix 1) (tensor (load x)) = tensor (load x) := by
    funext v
    rw [act_scalar,one_pow,one_mul]
  rw [← move_comp,eq,Cut16.move,act,compress_tensor]

theorem common_target (x y z : Input)
    (hx : ∃ U : Matrix10, Unitary16.Unitary U ∧ Cut16.move U x = z)
    (hy : ∃ U : Matrix10, Unitary16.Unitary U ∧ Cut16.move U y = z) :
    ∃ U : Matrix10, Unitary16.Unitary U ∧ Cut16.move U x = y := by
  obtain ⟨U,hu,rfl⟩ := hx
  obtain ⟨V,hv,eq⟩ := hy
  obtain ⟨W,hw,inv⟩ := undo V hv
  refine ⟨_,comp_unitary W U hw hu,?_⟩
  rw [move_comp,← eq,inv]

#print axioms undo
#print axioms common_target
#print axioms scalar_unitary
#print axioms act_scalar
#print axioms scalar_phase
end Orbit89
