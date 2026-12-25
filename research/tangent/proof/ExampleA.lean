import ChartA

noncomputable section
namespace PairProbe
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single Rest BasisF Finset LinearF Audit FrameBudget
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6500000
set_option maxRecDepth 4500

theorem real_A (a b : ℝ) (u : 4*a^2+6*b^2 = 1)
    (levelA : 5*b^4-b^2+23/972=0) (small : b^2 ≤ 1/20) :
    let x := fieldA a b
    N x = 1 ∧ P₁ x = 7/54 ∧ 972*P₂ x = 81 ∧ oneMass x = 0 ∧ LeastFrame x ∧
    emb (PairLift.lift deltaA) ∈ tangent x ∧
    Kform x (-9) (PairLift.lift deltaA) (PairLift.lift deltaA) = -288*(a^2-2*b^2) ∧
    ¬ (combined x (-9) standard).PosSemidef := by
  intro x
  obtain ⟨e,g,h⟩ := polynomialsA a b
  have n : N x = 1 := e.trans u
  have ap : a^2 = (1-6*b^2)/4 := by linarith only [u]
  have s : S x = 56/27 := by
    rw [show S x = _ from g,show a^4 = (a^2)^2 by ring,ap]
    linarith only [levelA]
  have p : P₁ x = 7/54 := by rw [S_purity] at s; linarith only [s]
  have v : W x = 23/27 := by
    rw [show W x = _ from h,ap]
    linarith only [levelA]
  have q : 972*P₂ x = 81 := by rw [show 972*P₂ x = 58+27*W x from Attack91.score x n p,v]; norm_num
  have j : J (-9) x = 45 := by rw [J,v,s];norm_num
  have f := zero_frame (ampA a b)
  have y := curveA a b
  refine ⟨n,p,q,f.1,f.2,(jet_tangent _ _ _ _ y).1,?_,?_⟩
  · rw [k_diag,jet_value x _ _ _ y n p,j]
    linarith only [u]
  exact jet_detect x _ _ _ y n p (-9) _ (in_standard deltaA) (by linarith only [j,u,small])

theorem example81 :
    ∃ x : Input, N x = 1 ∧ P₁ x = 7/54 ∧ 972*P₂ x = 81 ∧
      oneMass x = 0 ∧ LeastFrame x ∧ ¬ (combined x (-9) standard).PosSemidef := by
  let f (z : ℝ) := 5*z^2 - z + 23/972
  obtain ⟨z,h,hz⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1/20 by norm_num)
    (f:=fun t => -f t) (by unfold f;fun_prop) (show (0:ℝ) ∈ Set.Icc (-f 0) (-f (1/20)) by
      norm_num [Set.mem_Icc,f])
  let a := Real.sqrt ((1-6*z)/4)
  let b := Real.sqrt z
  have ap : a^2 = (1-6*z)/4 := Real.sq_sqrt (by linarith only [h.2])
  have bp : b^2 = z := Real.sq_sqrt h.1
  have eq : 5*b^4-b^2+23/972 = 0 := by
    rw [show b^4 = (b^2)^2 by ring,bp]
    exact neg_eq_zero.mp hz
  obtain ⟨n,p,q,m,l,_,_,fail⟩ := real_A a b (by linarith only [ap,bp]) eq (by rw [bp];exact h.2)
  exact ⟨_,n,p,q,m,l,fail⟩

end PairProbe
#check PairProbe.real_A
#print axioms PairProbe.real_A
#check PairProbe.example81
#print axioms PairProbe.example81
