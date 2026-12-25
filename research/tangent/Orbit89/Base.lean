import Dual89.Summary
import Affine.Classification
noncomputable section
namespace Orbit89
open Purity16 Fock16 DeletionFock16
def shrink (x : Space) : Space :=
  WithLp.toLp 2 fun s => if miss first s = 0 then x s / 3 else x s

theorem shrink_apply (x : Space) (s : Finset Orb) :
    shrink x s = if miss first s = 0 then x s / 3 else x s := rfl

theorem shrink_grade {x : Space} (hx : grade 4 x) : grade 4 (shrink x) := by
  intro s ne
  simp [shrink_apply,hx s ne]
#print axioms shrink_apply
#print axioms shrink_grade
end Orbit89
