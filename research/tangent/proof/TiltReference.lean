import TiltSaddles

noncomputable section
namespace PairProbe
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Fock16 Connect Ten Finset FrameBudget
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6500000
set_option maxRecDepth 4500

theorem tilt_reference (b : ℝ) (u : b^2 = 1/18) :
    let x := fieldB (3*b) b b
    let r := tiltDir (ampB (3*b) b b) 0 2
    let v := tiltDir (ampB (3*b) b b) 4 6
    N x = 1 ∧ P₁ x = 7/54 ∧ 972*P₂ x = 89 ∧ emb r ∈ tangent x ∧ emb v ∈ tangent x ∧
    Kform x 0 r r = 28/3 ∧ Kform x 0 v v = 52/9 := by
  intro x r v
  obtain ⟨e,g,h⟩ := polynomialsB (3*b) b b
  have n : N x = 1 := by rw [show N x = _ from e,mul_pow,u];norm_num
  have s : S x = 56/27 := by rw [show S x = _ from g,mul_pow,u];norm_num
  have p : P₁ x = 7/54 := by rw [S_purity] at s;linarith
  have w : W x = 31/27 := by
    rw [show W x = _ from h]
    linarith only [congrArg (fun z : ℝ => z^2) u]
  have q : 972*P₂ x = 89 := by
    rw [show 972*P₂ x = 58+27*W x from Attack91.score x n p,w];norm_num
  obtain ⟨a,c⟩ := path_cost x r _ _ _ (tiltCPath (3*b) b b) n p 0
  obtain ⟨d,f⟩ := path_cost x v _ _ _ (tiltBPath (3*b) b b) n p 0
  refine ⟨n,p,q,a,d,?_,?_⟩
  · rw [c,Audit.J,w,s]
    linarith only [u,congrArg (fun z : ℝ => z^2) u]
  rw [f,Audit.J,w,s]
  linarith only [u,congrArg (fun z : ℝ => z^2) u]

end PairProbe
#check PairProbe.tilt_reference
#print axioms PairProbe.tilt_reference
