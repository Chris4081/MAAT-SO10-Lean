import Seven.Final

noncomputable section
namespace Seven
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 8500000

/-- Residual upper bound including the two real endpoints, on this family only. -/
theorem phaseSlack (a : ℂ) (b : ℝ) (ha : ‖a‖^2 = 9) (hb : b^2 = 1/18) :
    let x := phState a b
    let q := 972*P₂ x
    (W x+8/27)*(31/27-W x) - residualSq x (1-(89-q)/40) =
      (89-q)*(134-q)/3645 ∧ 0 ≤ (89-q)*(134-q)/3645 := by
  intro x q
  have eq : q = 77+4*a.re := phScore a b ha hb
  have w : W x = (q-58)/27 := by
    obtain ⟨n,p⟩ := phData a b ha hb
    have h : q = 58+27*W x := Attack91.score x n p
    linarith only [h]
  constructor
  · rw [w,eq,residualExact a b ha hb]
    ring
  have ar : a.re ≤ 3 := by
    rw [Complex.sq_norm,Complex.normSq_apply] at ha
    nlinarith only [ha,sq_nonneg a.im]
  exact div_nonneg (mul_nonneg (by linarith only [eq,ar]) (by linarith only [eq,ar])) (by norm_num)

/-- A zero leading phase derivative and all ten scalar equations miss the obstruction. -/
theorem tensor65 :
    ∃ ψ : State, Alternating ψ ∧ normalized ψ ∧ p₁ ψ = 7/54 ∧ 972*p₂ ψ = 65 ∧
      Diag (compress ψ) ∧ Eqns (compress ψ) (27/5) ∧
      HasDerivAt (fun r => W (line (compress ψ)
        (bladeDir phIndex (Complex.I*(compress ψ phIndex))) r)) 0 0 ∧
      (∀ k, ¬Slope (compress ψ) k) ∧
      ∀ U : Matrix10, Unitary16.Unitary U → Diag (Cut16.move U (compress ψ)) → ∀ m : ℝ,
      ∑ A ∈ triples, loss (Cut16.move U (compress ψ)) m A =
        64/405 + (m-2/5)^2*(1280/729) := by
  let b := Real.sqrt (1/18)
  have ha : ‖(-3:ℂ)‖^2 = 9 := by norm_num
  have hb : b^2 = 1/18 := Real.sq_sqrt (by norm_num)
  let x := phState (-3) b
  obtain ⟨n,p⟩ := phData (-3) b ha hb
  have d := phDiag (-3) b ha hb
  have score : 972*P₂ x = 65 := by rw [phScore _ _ ha hb]; norm_num
  refine ⟨tensor (load x),tensor_alt _,(tensor_norm _ (load_grade _)).trans
    ((load_norm _).trans n),p,score,?_⟩
  rw [compress_tensor]
  refine ⟨d,?_,?_,?_,?_⟩
  · have eq := phEqns (-3) b ha hb
    norm_num at eq
    exact eq
  · unfold x
    rw [phFirst,←mul_assoc]
    simpa using phTangent (-3) b hb
  · intro k s
    have z := Finset.sum_eq_zero ((slope_iff x n p d k).mp s)
    rw [total_loss,residualExact _ _ ha hb] at z
    norm_num at z
    nlinarith only [z,sq_nonneg (mu k-2/5)]
  intro U hu dg m
  rw [phaseRowsExact _ _ ha hb m U hu dg]
  norm_num
  ring

end Seven
#check Seven.phaseSlack
#print axioms Seven.phaseSlack
#check Seven.tensor65
#print axioms Seven.tensor65
