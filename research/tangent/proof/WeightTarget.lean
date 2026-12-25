import DualTurn

noncomputable section
namespace BasisF
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 8500000

/-- No global optimality or choice of a natural frame in this predicate. -/
def Candidate (x : Input) (k : ℝ) : Prop :=
  N x = 1 ∧ P₁ x = 7/54 ∧ 89 < 972*P₂ x ∧ 972*P₂ x < 90.69808 ∧
  -718497/242393 ≤ k ∧ k < 67/10 ∧ Slope x k ∧
  (∀ v, normalResponse x v = 0 → quadratic (lag x k) x v ≤ 0) ∧
  0 < oneMass x ∧ TwoSteps x ∧ (∀ i j : Orb, i < j →
    ∃ A B C D E : ℝ, Profile x i j A B C D E ∧ test A B C D E)

theorem tensor_candidate (ψ : State) (alt : Alternating ψ) (n : normalized ψ)
    (p : p₁ ψ = 7/54)
    (mx : ∀ φ : State, Alternating φ → normalized φ → p₁ φ = 7/54 → p₂ φ ≤ p₂ ψ)
    (high : 89 < 972*p₂ ψ) :
    ∃ k : ℝ, ∃ U : Matrix10, Unitary16.Unitary U ∧
      let x := Cut16.move U (compress ψ)
      P₂ x = p₂ ψ ∧ Candidate x k ∧ Linked x ∧
      ∀ V : Matrix10, Unitary16.Unitary V →
        let y := Cut16.move V (compress ψ)
        Slope y k ∧ (∀ v, normalResponse y v = 0 → quadratic (lag y k) y v ≤ 0) ∧
          (Diag y → orbitalK y = k) := by
  obtain ⟨k,kl,ku,all,U,hu,h⟩ := joint_tensor ψ alt n p mx
  let x := Cut16.move U (compress ψ)
  obtain ⟨nx,px,q⟩ := transport ψ alt n p U hu
  have t := at_minimum x h
  have m : Meet x 1 := tensor_one ψ alt n p high U hu
  have b : 89 < 972*P₂ x := by rw [show P₂ x = _ from q];exact high
  exact ⟨k,U,hu,q,⟨nx,px,b,unrestrictedTight x nx px,kl,ku,(all U hu).1,(all U hu).2.1,
    (one_pos x).mpr m,t,inherits x t⟩,(linked_iff x).mpr h,all⟩

/-- A feasibility question with no hypothesis of global maximality. -/
theorem target :
    IsGreatest {q : ℝ | ∃ ψ : State, Alternating ψ ∧ normalized ψ ∧
      p₁ ψ = 7/54 ∧ p₂ ψ = q} (89/972) ↔ ¬ ∃ x k, Candidate x k := by
  constructor
  · rintro h ⟨x,k,n,p,b,_⟩
    have m : P₂ x ≤ 89/972 := h.2 ⟨tensor (load x),tensor_alt _,
      (tensor_norm _ (load_grade x)).trans ((load_norm _).trans n),p,rfl⟩
    linarith only [m,b]
  intro none
  obtain ⟨m,⟨⟨x,n,p,q⟩,maxi⟩,lb,_⟩ := maximumTight
  let ψ := tensor (load x)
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
    obtain ⟨k,U,_,_,c,_⟩ := tensor_candidate ψ a u f h hi
    exact none ⟨_,k,c⟩
  have val : p₂ ψ = 89/972 := by linarith only [g,lb,ub]
  refine ⟨⟨ψ,a,u,f,val⟩,?_⟩
  rintro r ⟨φ,e,w,l,rfl⟩
  exact (h φ e w l).trans_eq val

end BasisF
#check BasisF.tensor_candidate
#print axioms BasisF.tensor_candidate
#check BasisF.target
#print axioms BasisF.target
