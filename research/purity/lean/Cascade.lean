import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic
noncomputable section
namespace SharedR
set_option maxHeartbeats 5500000

-- N is the squared norm. W is the squared norm of the exterior square.
def Base (N W t : ℝ) : Prop :=
  ∃ R : ℝ, R ≤ (N-t)^2 ∧ W-R ≤ 6*t*(N-t)

theorem base (N W t : ℝ) (h : Base N W t) :
    W ≤ N^2+4*N*t-5*t^2 := by
  obtain ⟨R,a,b⟩ := h
  linarith

#print axioms base
end SharedR
