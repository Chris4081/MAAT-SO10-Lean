import FermionGeometry.Unitary16
/-! Change all orbital coordinates by one common matrix. The tensor power
    commutes with slot permutations and two-copy overlaps are preserved. -/
noncomputable section
namespace Orbit16
open Equiv Function Finset Purity16 Unitary16
open scoped ComplexConjugate
set_option maxHeartbeats 5500000
abbrev Matrix10 := Orb → Orb → ℂ

theorem slots {α : Type} [Fintype α] [DecidableEq α] (U : Matrix10)
    (ψ : (α → Orb) → ℂ) (x : α → Orb) (σ : Perm α) :
    act U ψ (x ∘ σ) = act U (fun v => ψ (v ∘ σ)) x := by
  let e := σ.symm.arrowCongr (Equiv.refl Orb)
  unfold act
  rw [← e.sum_comp]
  refine sum_congr rfl fun v _ => ?_
  change (∏ i, U (x (σ i)) (v (σ i))) * ψ (v ∘ σ) = _
  exact congrArg (fun z => z * ψ (v ∘ σ)) (Equiv.prod_comp σ (fun i => U (x i) (v i)))

theorem alternating (U : Matrix10) (ψ : State) (h : Alternating ψ) :
    Alternating (act U ψ) := by
  intro x σ
  rw [slots,act,act,mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [h v σ,mul_left_comm]

theorem twice (U : Matrix10) (ψ : State) : copies (act U ψ) = act U (copies ψ) := by
  funext x
  let e := Equiv.sumArrowEquivProdArrow I I Orb
  unfold copies act
  rw [← e.symm.sum_comp (fun v => (∏ i, U (x i) (v i)) * (ψ (v ∘ Sum.inl) * ψ (v ∘ Sum.inr))),
      Fintype.sum_prod_type,Finset.sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [Fintype.prod_sum_type]
  change ((∏ i, U (x (.inl i)) (a i)) * ψ a) * ((∏ i, U (x (.inr i)) (b i)) * ψ b) =
    ((∏ i, U (x (.inl i)) (a i)) * (∏ i, U (x (.inr i)) (b i))) * (ψ a * ψ b)
  ring

theorem overlap_eq (U : Matrix10) (hu : Unitary16.Unitary U) (ψ : State) (σ : Perm Slots) :
    overlap (act U ψ) σ = overlap ψ σ := by
  unfold overlap
  simp_rw [twice, slots U (copies ψ) _ σ]
  exact iso U hu (copies ψ) (fun v => copies ψ (v ∘ σ))

theorem pure_eq (U : Matrix10) (hu : Unitary16.Unitary U) (ψ : State) (n : ℕ) (hn : n ≤ 4) :
    purity (act U ψ) n = purity ψ n := by
  rw [purity,purity,← swap_trace _ n hn,← swap_trace _ n hn,overlap_eq U hu]

end Orbit16
