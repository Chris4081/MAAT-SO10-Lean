import Connect.ClosestPath
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/- Integrate every skew-Hermitian generator, with real parameter.
   Unitarity is phrased in precisely the coordinate convention of Cut16. -/
noncomputable section
namespace Connect
open Orbit16 Paper16 Purity16 Orbit89 AffineAttainment
open scoped Matrix
set_option maxHeartbeats 4200000

def flow (A : Matrix10) (t : ℝ) : Matrix10 :=
  fun i j => (NormedSpace.exp ℝ (t • Matrix.of A) : Matrix Orb Orb ℂ) i j

theorem flow_zero (A : Matrix10) : flow A 0 = idFrame := by
  funext i j
  rw [flow,zero_smul,NormedSpace.exp_zero,Matrix.one_apply]
  rfl

theorem flow_unitary (A : Matrix10) (skew : (Matrix.of A)ᴴ = -(Matrix.of A)) (t : ℝ) :
    Unitary16.Unitary (flow A t) := by
  have m : (Matrix.of (flow A t))ᴴ * Matrix.of (flow A t) = 1 := by
    change (NormedSpace.exp ℝ (t • Matrix.of A))ᴴ * NormedSpace.exp ℝ (t • Matrix.of A) = 1
    rw [← Matrix.exp_conjTranspose,Matrix.conjTranspose_smul,skew,star_trivial,smul_neg]
    rw [← Matrix.exp_add_of_commute ℝ _ _ (Commute.refl _).neg_left,neg_add_cancel,NormedSpace.exp_zero]
  intro i j
  rw [← Matrix.one_apply (α:=ℂ), ← m]
  rfl

open scoped Matrix.Norms.Operator in
theorem flow_derivative (A : Matrix10) (i j : Orb) :
    HasDerivAt (fun t => flow A t i j) (A i j) 0 := by
  let l : Matrix Orb Orb ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun M => M i j, map_add' := by intros; rfl, map_smul' := by intros; rfl }
  have m : HasDerivAt (fun t : ℝ => NormedSpace.exp ℝ (t • Matrix.of A)) (Matrix.of A) 0 := by
    simpa only [zero_smul,NormedSpace.exp_zero,one_mul] using
      (hasDerivAt_exp_smul_const (Matrix.of A) (0:ℝ))
  have g := l.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 m
  exact g

end Connect
#check Connect.flow_zero
#print axioms Connect.flow_zero
#check Connect.flow_unitary
#print axioms Connect.flow_unitary
#check Connect.flow_derivative
#print axioms Connect.flow_derivative
