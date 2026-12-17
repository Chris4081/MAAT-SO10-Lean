import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-! Page 4, Equation (4). Integer entries, no floating point conversion. -/
namespace MAAT

def curvatureMatrix : Matrix (Fin 4) (Fin 4) ℤ :=
  !![16,24,0,0; 12,24,0,0; 8,16,2,6; 8,16,2,-6]

theorem curvature_det : curvatureMatrix.det = -2304 := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.det_fin_three]
  decide +kernel

/-- The four linear equations are over the actual coefficient field. -/
theorem transverse_unique {x y z w : ℝ}
    (h₀ : 16*x+24*y = 0) (h₁ : 12*x+24*y = 0)
    (hp : 8*x+16*y+2*z+6*w = 0) (hm : 8*x+16*y+2*z-6*w = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 ∧ w = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem radial_unique {v p q : ℝ} (hv : 0 < v)
    (d₁ : 2*v*p+4*v^3*q = 0) (d₂ : 2*p+12*v^2*q = 0) :
    p = 0 ∧ q = 0 := by
  have he : v^3*q = 0 := by linear_combination (v*d₂ - d₁)/8
  have hq := (mul_eq_zero.mp he).resolve_left (by positivity)
  exact ⟨by simpa [hq] using d₂, hq⟩

/-- Edge multiplicities in a loopless labelled contraction of four copies. -/
theorem opposite_edges {a b c d e f : ℕ}
    (h₁ : a+b+c = 4) (h₂ : a+d+e = 4)
    (h₃ : b+d+f = 4) (h₄ : c+e+f = 4) :
    a = f ∧ b = e ∧ c = d := by omega

theorem three_vertices {a b c : ℕ} (h₁ : a+b = 4)
    (h₂ : a+c = 4) (h₃ : b+c = 4) :
    a = 2 ∧ b = 2 ∧ c = 2 := by omega

theorem four_patterns {a b c : ℕ} (h : a+b+c = 4) (hab : b ≤ a) (hbc : c ≤ b) :
    (a,b,c) = (4,0,0) ∨ (a,b,c) = (3,1,0) ∨
    (a,b,c) = (2,2,0) ∨ (a,b,c) = (2,1,1) := by
  simp only [Prod.mk.injEq]
  omega

end MAAT
