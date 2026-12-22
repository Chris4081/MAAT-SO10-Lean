import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic
noncomputable section
namespace SharedJ
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 8500000
abbrev V := EuclideanSpace ℂ (Fin 4)
abbrev W := EuclideanSpace ℂ (Fin 6)
def wedge (x y : V) : W := !₂[x 0*y 1-x 1*y 0, x 0*y 2-x 2*y 0,
    x 0*y 3-x 3*y 0, x 1*y 2-x 2*y 1, x 1*y 3-x 3*y 1, x 2*y 3-x 3*y 2]

theorem gram (x y : V) :
    ‖wedge x y‖^2 + ‖⟪x,y⟫_ℂ‖^2 = ‖x‖^2*‖y‖^2 := by
  simp [EuclideanSpace.norm_sq_eq, PiLp.inner_apply,Fin.sum_univ_succ,
    wedge,Complex.sq_norm,Complex.normSq_apply,RCLike.inner_apply]
  ring

theorem col (x y : V) : ‖wedge x y‖ ≤ ‖x‖*‖y‖ := by
  nlinarith only [gram x y,sq_nonneg ‖⟪x,y⟫_ℂ‖,norm_nonneg (wedge x y),
    mul_nonneg (norm_nonneg x) (norm_nonneg y)]

-- Signs from the complementary exterior triples are included in x.
theorem complementary (x y : Fin 4 → V) :
    ‖∑ i, wedge (x i) (y i)‖^2 ≤
      (∑ i, ‖x i‖^2)*(∑ i, ‖y i‖^2) := by
  have h := (norm_sum_le Finset.univ (fun i => wedge (x i) (y i))).trans
    (Finset.sum_le_sum (fun i _ => col (x i) (y i)))
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq _ (fun i => ‖x i‖) (fun i => ‖y i‖))
#print axioms gram
#print axioms col
#print axioms complementary
end SharedJ
