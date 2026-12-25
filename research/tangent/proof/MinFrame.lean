import SingleGap
import PhysicalRest

noncomputable section
namespace BasisF
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 8500000

def LeastFrame (x : Input) : Prop :=
  ∀ V : Matrix10, Unitary16.Unitary V → oneMass x ≤ oneMass (Cut16.move V x)

theorem least_move (x : Input) : ∃ U : Matrix10, Unitary16.Unitary U ∧
    LeastFrame (Cut16.move U x) := by
  obtain ⟨U,hU,m⟩ := Single.minimize x
  refine ⟨U,hU,fun V hV => ?_⟩
  rw [←move_comp]
  exact m _ (comp_unitary V U hV hU)

theorem joint_tensor (ψ : State) (alt : Alternating ψ) (n : normalized ψ)
    (p : p₁ ψ = 7/54)
    (mx : ∀ φ : State, Alternating φ → normalized φ → p₁ φ = 7/54 → p₂ φ ≤ p₂ ψ) :
    ∃ k : ℝ, -718497/242393 ≤ k ∧ k < 67/10 ∧
      (∀ U : Matrix10, Unitary16.Unitary U →
        let x := Cut16.move U (compress ψ)
        Slope x k ∧ (∀ v, normalResponse x v = 0 → quadratic (lag x k) x v ≤ 0) ∧
          (Diag x → orbitalK x = k)) ∧
      (∃ U : Matrix10, Unitary16.Unitary U ∧ LeastFrame (Cut16.move U (compress ψ))) := by
  obtain ⟨k,s,b,natural,all⟩ := tensor_recover ψ alt n p mx
  refine ⟨k,?_,(abs_lt.mp b).2,?_,least_move _⟩
  · obtain ⟨V,hv,dv⟩ := natural
    obtain ⟨nv,pv,_⟩ := transport ψ alt n p V hv
    rw [←(all V hv dv).2.1]
    exact RestMargin.maximum_floor _ nv pv dv (Rest.maximal_move ψ alt mx V hv)
  intro U hu x
  obtain ⟨nx,px,_⟩ := transport ψ alt n p U hu
  have sk := multiplierMove U hu _ k s
  exact ⟨sk,tangent_second x nx px (Rest.maximal_move ψ alt mx U hu) k sk,
    fun d => (all U hu d).2.1⟩

end BasisF
#check BasisF.least_move
#print axioms BasisF.least_move
#check BasisF.joint_tensor
#print axioms BasisF.joint_tensor
