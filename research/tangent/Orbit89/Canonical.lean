import Orbit89.Block
import Orbit89.Polar

/- Use the actual polar matrix to preserve the two natural eigenspaces.
   The existential skew form from CPair.square_shape would not retain
   the zero off-block entries in its statement. -/
noncomputable section
namespace Orbit89
open Purity16 CPair YangOrbit
set_option maxHeartbeats 3600000

theorem canonical (y : Paper16.Input) (unit : ∑ i, ‖y i‖^2 = 1)
    (w : CPair.wt (CPair.coeff (Purity16.load y)) = 9/5)
    (cross : ∀ i j : Purity16.Orb, i.val < 4 → 4 ≤ j.val →
      CPair.polar (Purity16.load y) i j = 0) :
    ∃ (U : Orbit16.Matrix10) (a : ℂ), Unitary16.Unitary U ∧
      (∀ i j : Purity16.Orb, U i j ≠ 0 → (i.val < 4 ↔ j.val < 4)) ∧ ‖a‖^2 = 1/10 ∧
      Purity16.load (Cut16.move U y) = YangOrbit.representative a := by
  obtain ⟨gram,z,rep⟩ := polar_shape (load y) (load_grade y) ((load_norm y).trans unit) w
  obtain ⟨U,hu,r,block⟩ := block_rotate (polar (load y)) (polar_alt _) gram cross
  have e : load (Cut16.move U y) = z • make std (make std vac) := by
    refine tensor_inj (load_grade _) (square_grade _ _) ?_
    rw [Cut16.transform,rep,covariant U _ (polar_alt _) z (by rw [r];exact standard_alt),r]
  obtain ⟨a,ha,ea⟩ := standard _ ((Cut16.norm_preserved U hu y).trans unit) z e
  exact ⟨U,a,hu,block,ha,ea⟩

end Orbit89
#check Orbit89.canonical
#print axioms Orbit89.canonical
