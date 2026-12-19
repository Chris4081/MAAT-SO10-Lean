import MAATSO10.HeavyJets
import MAATSO10.ChannelUniqueness
/-! Falsification tests for the scope of the statements. -/
noncomputable section
namespace MAAT.Heavy

/-- Potential preservation and bijectivity alone do not suffice. The swap in
this counterexample is neither required to be smooth nor to preserve distances. -/
theorem potential_only_fails :
    ∃ (b : ℝ) (f : Fields → Fields), b ≠ 0 ∧ Function.Bijective f ∧
      (∀ z, energy 1 1 b 1 1 1 0 (f z) = energy 1 1 b 1 1 1 0 z) ∧
      shifted 1 1 b 1 1 1 0 1 (f 0) ≠ shifted 1 1 b 1 1 1 0 1 0 := by
  classical
  have hp : 0 < N (U phi) := by
    apply N_pos
    intro hu
    have e := U_euler phi
    rw [hu,phi_data.2.1] at e
    norm_num [dot] at e
  let b := -(756 + N (U phi)/2)/168
  let w : Fields := (phi,0)
  have he : energy 1 1 b 1 1 1 0 w = energy 1 1 b 1 1 1 0 0 := by
    rw [e0]
    simp only [energy,w,V,b,phi_data.1,phi_data.2.2.2,phi_data.2.1,n_sub,n0,
      one_smul,dot]
    simp only [Pi.zero_apply,zero_mul,Finset.sum_const_zero]
    ring
  refine ⟨b,Equiv.swap 0 w,by unfold b; linarith,(Equiv.swap 0 w).bijective,?_,?_⟩
  · intro z
    by_cases hz : z = 0
    · rw [hz,Equiv.swap_apply_left,he]
    by_cases hw : z = w
    · rw [hw,Equiv.swap_apply_right,he]
    rw [Equiv.swap_apply_of_ne_of_ne hz hw]
  · rw [Equiv.swap_apply_left,shifted,shifted,he]
    change _ + 1 * N (U phi)/2 ≠ _ + 1 * N (U 0)/2
    rw [u0,n0]
    linarith

end MAAT.Heavy

namespace MAAT.Channels

theorem wrong_sign :
    ∃ x, N (Heavy.U x) ≠ (15:ℝ)/4 * J5940 x + 45/4 * J2100 x + 75 * J45 x := by
  by_contra! h
  have e := (U_unique h).1
  norm_num at e

theorem wrong_norm :
    P phi ≠ 24 * (10*J5940 phi + 18*J2100 phi + 10*J45 phi) := by
  rw [← P_channels,phi_data.2.2.2]
  norm_num

end MAAT.Channels
