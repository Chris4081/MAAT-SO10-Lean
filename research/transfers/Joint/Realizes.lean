import Joint.Pairs
import Joint.Spectrum

/- The paired chart evaluated with the original partial traces. -/
noncomputable section
namespace PairLift
open Purity16 PairBox Paper16 FieldHessian Filter
open scoped Topology
set_option maxHeartbeats 6000000

def Realizes (x : PairAmp) (r : ℝ) :=
  (∑ i, ‖lift x i‖^2) = 1 ∧ P₁ (lift x) = 7/54 ∧
  spectralL 4 (lift x) = r ∧ P₂ (lift x) = value x

theorem realizes (x : PairAmp) (r : ℝ) (a : admissible x r) (g : gap x) : Realizes x r := by
  obtain ⟨n,d,e⟩ := a
  have p : P₁ (lift x) = 7/54 := by linarith only [totalSq x,d]
  refine ⟨(norm_sq x).trans n,p,(leading x g).trans e,?_⟩
  have u : ‖state x‖^2 = 1 := by rw [← loaded,load_norm,norm_sq,n]
  rw [P₁,loaded] at p
  have t := fock_score _ (graded x) u p
  rw [exterior] at t
  rw [P₂,loaded,value]
  linarith only [t]

end PairLift
#print axioms PairLift.realizes
