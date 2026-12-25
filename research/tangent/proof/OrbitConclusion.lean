import OrbitCap

noncomputable section
namespace FrameBudget
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single Rest BasisF Finset LinearF Audit
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6500000
set_option maxRecDepth 4500

theorem tensor_matrix (ψ : State) (alt : Alternating ψ) (n : normalized ψ)
    (p : p₁ ψ = 7/54)
    (mx : ∀ φ : State, Alternating φ → normalized φ → p₁ φ = 7/54 → p₂ φ ≤ p₂ ψ)
    (high : 89 < 972*p₂ ψ) :
    ∃ k : ℝ, ∃ U : Matrix10, Unitary16.Unitary U ∧
      let x := Cut16.move U (compress ψ)
      P₂ x = p₂ ψ ∧ Survivor x k ∧ LeastFrame x ∧ Coupled x k ∧
      JointMatrix x k ∧ (0 < cost x k ∧ cost x k < 76.77) ∧
      ∀ Y : Matrix10, Unitary16.Unitary Y →
        let y := Cut16.move Y (compress ψ)
        (972*p₂ ψ-89)/54000000 < oneMass y ∧
        ∃ A B : Tile, (A ∩ B).card = 1 ∧
          (972*p₂ ψ-89)/15000000000 < ‖load y A‖^2 * ‖load y B‖^2 := by
  obtain ⟨k,U,hu,e,c,l,b,q⟩ := tensor_joint ψ alt n p mx high
  exact ⟨k,U,hu,e,c,l,b,matrix_test _ _ c l,price_limit _ _ c,q⟩

/-- An explicitly open, equivalent search problem. -/
def Feasible (x : Input) (k : ℝ) :=
  Survivor x k ∧ LeastFrame x ∧ JointMatrix x k ∧ (0 < cost x k ∧ cost x k < 76.77) ∧
    (972*P₂ x-89)/54000000 < oneMass x ∧ (972*P₂ x-89)/15000000000 < maxOne x

theorem reduction :
    IsGreatest {q : ℝ | ∃ ψ : State, Alternating ψ ∧ normalized ψ ∧
      p₁ ψ = 7/54 ∧ p₂ ψ = q} (89/972) ↔ ¬ ∃ x k, Feasible x k := by
  constructor
  · rintro h ⟨x,k,s,_⟩
    exact LinearF.global_iff.mp h ⟨x,k,s⟩
  intro none
  obtain ⟨m,⟨⟨x,n,p,q⟩,maxi⟩,lb,_⟩ := maximumTight
  let ψ := Purity16.tensor (load x)
  have a : Alternating ψ := tensor_alt _
  have u : normalized ψ := (tensor_norm _ (load_grade x)).trans ((load_norm _).trans n)
  have f : p₁ ψ = 7/54 := p
  have g : p₂ ψ = m := q
  have h (φ : State) (e : Alternating φ) (w : normalized φ) (l : p₁ φ = 7/54) :
      p₂ φ ≤ p₂ ψ := by
    rw [g]
    exact maxi ⟨compress φ,(compress_norm φ e).trans w,
      by rw [P₁,tensor_compress φ e,l],by rw [P₂,tensor_compress φ e]⟩
  have ub : 972*p₂ ψ ≤ 89 := by
    by_contra! hi
    obtain ⟨k,U,_,_,c,l,_,j,b,_⟩ := tensor_matrix ψ a u f h hi
    exact none ⟨_,k,c,l,j,b,improved_cost _ c.1.1 c.1.2.1 c.1.2.2.1⟩
  have val : p₂ ψ = 89/972 := by linarith only [g,lb,ub]
  refine ⟨⟨ψ,a,u,f,val⟩,?_⟩
  rintro r ⟨φ,e,w,l,rfl⟩
  exact (h φ e w l).trans_eq val

end FrameBudget
#check FrameBudget.tensor_matrix
#print axioms FrameBudget.tensor_matrix
#check FrameBudget.reduction
#print axioms FrameBudget.reduction
