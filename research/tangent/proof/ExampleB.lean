import ChartB

noncomputable section
namespace PairProbe
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single Rest BasisF Finset LinearF Audit FrameBudget
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6500000
set_option maxRecDepth 4500

theorem real_B (a b c k : ℝ) (g : a^2+3*b^2 = 2/15) (h : b^2+c^2 = 13/45)
    (small : b^2 ≤ 1/200) (phase : a*c ≤ 0) (price : k ≤ 2) :
    let x := fieldB a b c
    N x = 1 ∧ P₁ x = 7/54 ∧ oneMass x = 0 ∧ LeastFrame x ∧
    emb (PairLift.lift deltaB) ∈ tangent x ∧
    Kform x k (PairLift.lift deltaB) (PairLift.lift deltaB) < -20 ∧
    ¬ (combined x k standard).PosSemidef := by
  intro x
  obtain ⟨e,g',h'⟩ := polynomialsB a b c
  have n : N x = 1 := by rw [show N x = _ from e];linarith only [g,h]
  have s : S x = 56/27 := by rw [show S x = _ from g',g,h];norm_num
  have p : P₁ x = 7/54 := by rw [S_purity] at s;linarith only [s]
  have v : W x ≤ 0.58 := by
    have d := sq_nonneg b
    have e1 := sq_nonneg c
    have l : c^2 ≤ 13/45 := by linarith only [h,d]
    have r : a^2 ≤ 2/15 := by linarith only [g,d]
    have j := mul_le_mul small small d (by norm_num)
    rw [show W x = _ from h']
    linarith only [mul_le_mul r l e1 (by norm_num),mul_nonpos_of_nonpos_of_nonneg phase d,
      j,mul_le_mul small l e1 (by norm_num)]
  have q : 20+4*J k x < 9*(8*a^2)+(9-k)*(32*b^2+48*c^2) := by
    have r : 5 ≤ 32*b^2+48*c^2-4*(56/27) := by linarith only [h,small]
    rw [J,s]
    linarith only [mul_le_mul (show (7:ℝ) ≤ 9-k by linarith only [price]) r (by norm_num)
       (by linarith only [price]),g,small,v]
  have f := zero_frame (ampB a b c)
  have y := curveB a b c
  refine ⟨n,p,f.1,f.2,(jet_tangent _ _ _ _ y).1,?_,?_⟩
  · rw [k_diag,jet_value x _ _ _ y n p]
    linarith only [q]
  exact jet_detect x _ _ _ y n p k _ (in_standard deltaB) (by linarith only [q])

end PairProbe
#check PairProbe.real_B
#print axioms PairProbe.real_B
