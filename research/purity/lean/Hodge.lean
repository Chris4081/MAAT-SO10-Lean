import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
noncomputable section
namespace VZero
-- In eight dimensions the second vector is the complementary coefficient list.
theorem projected_square {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x y : E) (q R : ℝ) (mass : ‖x‖^2 ≤ 1-q) (iso : ‖y‖ = ‖x‖)
    (pair : R = ‖inner ℂ x y‖^2) : R ≤ (1-q)^2 := by
  have h := norm_inner_le_norm (𝕜 := ℂ) x y
  rw [iso, ← sq] at h
  rw [pair]
  exact pow_le_pow_left₀ (norm_nonneg _) (h.trans mass) 2
#print axioms projected_square
end VZero
