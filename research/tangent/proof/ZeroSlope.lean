import ProjectionTest
import Rank
noncomputable section
namespace SevenAudit
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 4800000

theorem stationary_zero (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (w : W x = 0) :
    Slope x 9 ∧ Seven.Rows x 9 ∧ 972*P₂ x = 58 ∧ ∀ j, bladeWeight x 9 j = 0 := by
  have g : ‖gradient6 x‖^2 = 0 :=
    le_antisymm (by simpa only [w,mul_zero] using polar_max x n) (sq_nonneg _)
  have e : residualSq x (mu 9) = 0 := by
    rw [residual_formula x n dg,g,w,mu]
    ring
  have z := total_loss x (mu 9)
  rw [e,mul_zero] at z
  have s : Slope x 9 := (Seven.slope_iff x n p dg 9).mpr
    ((Finset.sum_eq_zero_iff_of_nonneg (fun A _ => loss_nonneg x (mu 9) A)).mp z)
  have q : 972*P₂ x = 58+27*W x := Attack91.score x n p
  refine ⟨s,(rows_iff x n p dg 9).mpr s,by simpa only [w,mul_zero,add_zero] using q,?_⟩
  intro j
  rw [bladeWeight,w]
  ring

theorem tensor_zero (ψ : State) (alt : Alternating ψ) (n : normalized ψ)
    (p : p₁ ψ = 7/54) (dg : Diag (compress ψ)) (q : 972*p₂ ψ = 58) :
    Slope (compress ψ) 9 ∧ Seven.Rows (compress ψ) 9 := by
  have nx : N (compress ψ) = 1 := by
    rw [N,← load_norm,← tensor_norm _ (load_grade _),tensor_compress ψ alt];exact n
  have px : P₁ (compress ψ) = 7/54 := by rw [P₁,tensor_compress ψ alt,p]
  have z : 972*P₂ (compress ψ) = 58+27*W (compress ψ) := Attack91.score _ nx px
  rw [P₂,tensor_compress ψ alt] at z
  have f := stationary_zero _ nx px dg (by linarith only [q,z])
  exact ⟨f.1,f.2.1⟩

end SevenAudit
#check SevenAudit.stationary_zero
#print axioms SevenAudit.stationary_zero
#check SevenAudit.tensor_zero
#print axioms SevenAudit.tensor_zero
