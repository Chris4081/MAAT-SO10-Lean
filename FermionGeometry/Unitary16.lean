import FermionGeometry.Purity16
/-! Unitary changes of orbitals on ordered tensors of any finite arity. -/
noncomputable section
namespace Unitary16
open Purity16
open scoped ComplexConjugate
set_option maxHeartbeats 3200000

def Unitary (U : Orb → Orb → ℂ) : Prop :=
  ∀ i j, ∑ k, conj (U k i)*U k j = if i=j then 1 else 0

def act {α : Type} [Fintype α] [DecidableEq α] (U : Orb → Orb → ℂ)
    (ψ : (α → Orb) → ℂ) (x : α → Orb) :=
  ∑ y, (∏ i, U (x i) (y i)) * ψ y

theorem kernel {α : Type} [Fintype α] [DecidableEq α]
    (U : Orb → Orb → ℂ) (hu : Unitary U) (y z : α → Orb) :
    (∑ x : α → Orb, conj (∏ i, U (x i) (y i)) * (∏ i, U (x i) (z i))) =
      if y=z then 1 else 0 := by
  simp only [map_prod,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (κ:=fun _ : α => Orb)
    (fun i k => conj (U k (y i)) * U k (z i))]
  unfold Unitary at hu
  simp only [hu]
  by_cases h : y=z
  · subst z; simp
  rw [if_neg h]
  obtain ⟨i,hi⟩ : ∃ i, y i ≠ z i := not_forall.mp (fun e => h (funext e))
  exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem iso {α : Type} [Fintype α] [DecidableEq α]
    (U : Orb → Orb → ℂ) (hu : Unitary U) (ψ φ : (α → Orb) → ℂ) :
    ∑ x, conj (act U ψ x) * act U φ x = ∑ x, conj (ψ x)*φ x := by
  let k (x y : α → Orb) := ∏ i, U (x i) (y i)
  calc
    _ = ∑ x, ∑ y, ∑ z, conj (k x y)*k x z * (conj (ψ y)*φ z) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [act,act,map_sum,Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [map_mul]
      unfold k
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul,k,kernel U hu]
      simp

theorem norm_eq {α : Type} [Fintype α] [DecidableEq α]
    (U : Orb → Orb → ℂ) (hu : Unitary U) (ψ : (α → Orb) → ℂ) :
    ∑ x, ‖act U ψ x‖^2 = ∑ x, ‖ψ x‖^2 := by
  have sq (z : ℂ) : conj z * z = ((‖z‖^2 : ℝ) : ℂ) := by
    rw [mul_comm,Complex.mul_conj,Complex.sq_norm]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_sum]
  simpa only [sq] using iso U hu ψ ψ

end Unitary16
