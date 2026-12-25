import RealMatrix
import PairEscape

noncomputable section
namespace LinearF
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single Rest BasisF Finset
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 4500000

/-- Admissibility without assuming either global optimality or frame minimality. -/
def Survivor (x : Input) (k : ℝ) :=
  BasisF.Candidate x k ∧ fderiv ℝ (objectiveF x) 0 = 0 ∧
  (∀ c, 0 ≤ form90 x c) ∧ (972*P₂ x-89)/540000000 < oneMass x ∧
  (972*P₂ x-89)/200000000000 < maxOne x

theorem simultaneous (ψ : State) (alt : Alternating ψ) (n : normalized ψ)
    (p : p₁ ψ = 7/54)
    (mx : ∀ φ : State, Alternating φ → normalized φ → p₁ φ = 7/54 → p₂ φ ≤ p₂ ψ)
    (high : 89 < 972*p₂ ψ) :
    ∃ k : ℝ, ∃ U : Matrix10, Unitary16.Unitary U ∧
      let x := Cut16.move U (compress ψ)
      P₂ x = p₂ ψ ∧ Survivor x k ∧ LeastFrame x ∧
      ∀ V : Matrix10, Unitary16.Unitary V →
        let y := Cut16.move V (compress ψ)
        Slope y k ∧ (∀ v, normalResponse y v = 0 → quadratic (lag y k) y v ≤ 0) ∧
        (Diag y → orbitalK y = k) ∧
        (972*p₂ ψ-89)/540000000 < oneMass y ∧
        ∃ A B : Tile, (A ∩ B).card = 1 ∧
          (972*p₂ ψ-89)/200000000000 < ‖load y A‖^2 * ‖load y B‖^2 := by
  obtain ⟨k,U,hu,e,c,l,z⟩ := tensor_candidate ψ alt n p mx high
  let x := Cut16.move U (compress ψ)
  have m : LeastFrame x := (linked_iff x).mp l
  obtain ⟨g,h⟩ := required x m
  have a : Survivor x k := ⟨c,g,(matrix_iff x).mp h,mass_bound x c.1 c.2.1 c.2.2.1,
    peak_bound x c.1 c.2.1 c.2.2.1⟩
  refine ⟨k,U,hu,e,a,m,?_⟩
  intro V hv
  obtain ⟨s,t,d⟩ := z V hv
  exact ⟨s,t,d,tensor_linear ψ alt n p _ high le_rfl V hv⟩

/-- Feasibility remains open. This theorem only reduces it. -/
theorem global_iff :
    IsGreatest {q : ℝ | ∃ ψ : State, Alternating ψ ∧ normalized ψ ∧
      p₁ ψ = 7/54 ∧ p₂ ψ = q} (89/972) ↔ ¬ ∃ x k, Survivor x k := by
  constructor
  · rintro h ⟨x,k,⟨n,p,b,_⟩,_⟩
    have m : P₂ x ≤ 89/972 := h.2 ⟨Purity16.tensor (load x),tensor_alt _,
      (tensor_norm _ (load_grade x)).trans ((load_norm _).trans n),p,rfl⟩
    linarith only [m,b]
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
    obtain ⟨k,U,_,_,c,_⟩ := simultaneous ψ a u f h hi
    exact none ⟨_,k,c⟩
  have val : p₂ ψ = 89/972 := by linarith only [g,lb,ub]
  refine ⟨⟨ψ,a,u,f,val⟩,?_⟩
  rintro r ⟨φ,e,w,l,rfl⟩
  exact (h φ e w l).trans_eq val

end LinearF
#check LinearF.simultaneous
#print axioms LinearF.simultaneous
#check LinearF.global_iff
#print axioms LinearF.global_iff
