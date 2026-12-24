import FermionGeometry.PairTensor16
/-! Unconditional transfer for grade-four Fock vectors in ten orbitals.
    p₁ and p₂ are computed from matrix partial traces on the ordered tensor.
    The wedge square is evaluated directly by the ten-axis pair operator. -/
noncomputable section
namespace Purity16
open Finset Equiv Function Fock16 DeletionFock16
set_option maxHeartbeats 4400000

theorem pair_wedge (X : Space) (hx : grade 4 X) :
    wedgeSq (tensor X) =
    ∑ i : Orb, ∑ j : Orb with i < j, ‖pair (put i X) (put j X)‖^2 := by
  have n : Fintype.card Slots = 8 := rfl
  unfold wedgeSq
  rw [orbit_sum (antisym_alt (tensor_alt X)),n,pairs_sum,Finset.sum_div]
  refine sum_congr rfl ?_
  intro i _
  rw [Finset.sum_div]
  refine sum_congr rfl ?_
  intro j hj
  have ij := (mem_filter.mp hj).2
  have hc : ({i,j}ᶜ : Finset Orb).card = Fintype.card Slots := by
    simp [card_compl,n,ij.ne,Orb]
  have h := single_fiber (α:=Slots) (f:=antisym (tensor X)) hc
    (‖pair (put i X) (put j X)‖^2 / 576)
    (fun _ xi w => norm_antisym_pair X hx ij xi w)
  rw [h,n]
  norm_num [Nat.factorial]
  ring

theorem fock_purity (X : Space) (hx : grade 4 X) (hu : ‖X‖^2 = 1) :
    (∑ i : Orb, ∑ j : Orb with i < j, ‖pair (put i X) (put j X)‖^2) =
      2 - 32*p₁ (tensor X) + 36*p₂ (tensor X) := by
  rw [← pair_wedge X hx]
  exact exterior_purity (tensor_alt X) ((tensor_norm X hx).trans hu)

theorem fock_score (X : Space) (hx : grade 4 X) (hu : ‖X‖^2 = 1)
    (p : p₁ (tensor X) = 7/54) :
    972*p₂ (tensor X) =
      58+27*(∑ i : Orb, ∑ j : Orb with i < j, ‖pair (put i X) (put j X)‖^2) := by
  linarith only [fock_purity X hx hu,p]

end Purity16
