import PairChart
import ChartA
import ChartB

noncomputable section
namespace PairProbe
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Fock16 Connect Ten Finset FrameBudget
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6500000
set_option maxRecDepth 4500

open PairLift (lift blade)
open PairBox (PairAmp)
def changeAmp (a : PairAmp) (i j : Orb) : PairAmp :=
  fun l => (if i ∈ blade l then a l else 0) - (if j ∈ blade l then a l else 0)
def tiltDir (a : PairAmp) (i j : Orb) := axisDir (lift a) i - axisDir (lift a) j

theorem lift_edge (a : PairAmp) (i j : Orb) :
    tiltDir a i j = lift (changeAmp a i j) := by
  funext l
  simp only [tiltDir,Pi.sub_apply,axisDir]
  change (if i ∈ (numbering l).val then PairLift.state a (numbering l).val else 0) -
    (if j ∈ (numbering l).val then PairLift.state a (numbering l).val else 0) =
    PairLift.state (changeAmp a i j) (numbering l).val
  by_cases e : ∃ k, blade k = (numbering l).val
  · obtain ⟨k,h⟩ := e
    rw [←h,PairLift.at_blade,PairLift.at_blade]
    by_cases hi : i ∈ blade k <;> by_cases hj : j ∈ blade k <;> simp [changeAmp,hi,hj]
  push Not at e
  simp [PairLift.outside _ _ e]

structure TiltPath (x u : Input) (m g d : ℝ) : Prop where
  nv : N u = m
  norm : ∀ r, N (line x u r) = N x + m*r^2
  spec : ∀ r, S (line x u r) = S x + g*r^2 + r^4*S u
  wedge : ∀ r, W (line x u r) = W x + d*r^2 + r^4*W u

theorem path_cost (x u : Input) (m g d : ℝ) (path : TiltPath x u m g d)
    (n : N x = 1) (p : P₁ x = 7/54) (k : ℝ) :
    emb u ∈ tangent x ∧ Kform x k u u = 2*m*Audit.J k x - 9*d - (9-k)*g := by
  refine ⟨(mem_tan x u).mpr ⟨?_,?_⟩,?_⟩
  · rw [Audit.radial,path.norm,path.nv]
    ring
  · have e (r : ℝ) : level (line x u r) = level x + r*0 + r^2*(g-112/27*m*N x) +
        r^3*0 + r^4*level u := by
      unfold level
      rw [path.spec,path.norm,path.nv]
      ring
    exact (poly_deriv (f:=fun r => level (line x u r)) e).1.deriv
  rw [k_diag]
  unfold quadratic
  simp only [Audit.split_lag x n p k,Audit.J,path.norm,path.spec,path.wedge,path.nv,n]
  ring

end PairProbe
#check PairProbe.lift_edge
#print axioms PairProbe.lift_edge
#check PairProbe.path_cost
#print axioms PairProbe.path_cost
