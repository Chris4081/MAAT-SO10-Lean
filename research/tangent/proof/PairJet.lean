import ProbeJoint

noncomputable section
namespace PairProbe
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single Rest BasisF Finset LinearF Audit FrameBudget
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6500000
set_option maxRecDepth 4500

structure EvenJet (x w : Input) (s d : ℝ) : Prop where
  norm : ∀ t, N (line x w t) = N x + 2*t^2
  spec : ∀ t, S (line x w t) = S x + s*t^2 + t^4*S w
  wedge : ∀ t, W (line x w t) = W x + d*t^2 + t^4*W w

theorem jet_tangent (x w : Input) (s d : ℝ) (h : EvenJet x w s d) :
    emb w ∈ tangent x ∧ N w = 2 := by
  have g : N w = 2 := by linarith only [n_line x w (-1),h.norm 1,h.norm (-1)]
  refine ⟨(mem_tan x w).mpr ⟨?_,?_⟩,g⟩
  · unfold Audit.radial
    rw [h.norm,g]
    ring
  have p (t : ℝ) : level (line x w t) = level x + t*0 + t^2*(s-224/27*N x) +
      t^3*0 + t^4*level w := by
    unfold level
    rw [h.spec,h.norm,g]
    ring
  exact (poly_deriv (f:=fun t => level (line x w t)) p).1.deriv

theorem jet_value (x w : Input) (s d : ℝ) (h : EvenJet x w s d)
    (n : N x = 1) (p : P₁ x = 7/54) (k : ℝ) :
    quadratic (lag x k) x w = 9*d+(9-k)*s-4*J k x := by
  have r := (jet_tangent _ _ _ _ h).2
  unfold quadratic
  simp only [split_lag x n p k,J,h.norm,h.spec,h.wedge,r,n]
  ring

theorem jet_detect (x w : Input) (s d : ℝ) (h : EvenJet x w s d)
    (n : N x = 1) (p : P₁ x = 7/54) (k : ℝ)
    (f : Fin 1 → Order10) (raw : InTest (rawCol f) w)
    (g : 4*J k x < 9*d+(9-k)*s) : ¬ (combined x k f).PosSemidef := by
  apply detects x w k f raw (jet_tangent _ _ _ _ h).1
  rw [jet_value _ _ _ _ h n p]
  exact sub_pos.mpr g

end PairProbe
#check PairProbe.jet_tangent
#print axioms PairProbe.jet_tangent
#check PairProbe.jet_value
#print axioms PairProbe.jet_value
#check PairProbe.jet_detect
#print axioms PairProbe.jet_detect
