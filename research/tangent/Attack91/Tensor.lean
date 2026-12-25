import Attack91.Global

/-! A second entry point with arbitrary ordered tensor amplitudes.
This makes the partial trace convention explicit and checks surjectivity. -/
noncomputable section
namespace Attack91
open Purity16 Paper16
open scoped ComplexOrder
set_option maxHeartbeats 4200000

theorem tensor91 (ψ : State) (alt : Alternating ψ) (unit : normalized ψ)
    (p : p₁ ψ = 7/54) :
    wedgeSq ψ < 11/9 ∧ p₂ ψ < 91/972 := by
  have n : ∑ i, ‖compress ψ i‖^2 = 1 := by
    rw [← load_norm,← tensor_norm _ (load_grade _),tensor_compress ψ alt]
    exact unit
  have q : P₁ (compress ψ) = 7/54 := by
    rw [P₁,tensor_compress ψ alt,p]
  have z := unrestricted91 (compress ψ) n q
  rw [P₂,tensor_compress ψ alt] at z
  constructor <;> linarith only [z,Purity16.score alt unit p]

theorem traces91 (ψ : State) (alt : Alternating ψ) (unit : normalized ψ)
    (p : (gamma ψ 1 * gamma ψ 1).trace = (7/54 : ℂ)) :
    (gamma ψ 1).PosSemidef ∧ (gamma ψ 2).PosSemidef ∧
    (gamma ψ 1).trace = 1 ∧ (gamma ψ 2).trace = 1 ∧
    (∑ i, ∑ j, ‖gamma ψ 2 i j‖^2) < 91/972 := by
  have u : p₁ ψ = 7/54 := by
    unfold p₁ purity
    rw [p];norm_num
  have v := (tensor91 ψ alt unit u).2
  unfold p₂ purity at v
  rw [trace_hs,Complex.ofReal_re] at v
  exact ⟨positive_density ψ 1,positive_density ψ 2,trace_one unit 1,trace_one unit 2,v⟩

theorem tensorMaximum :
    ∃ m : ℝ, IsGreatest {q : ℝ | ∃ ψ : State, Alternating ψ ∧ normalized ψ ∧
        p₁ ψ = 7/54 ∧ p₂ ψ = q} m ∧ 89/972 ≤ m ∧ m < 91/972 := by
  obtain ⟨m,hm,lo,hi⟩ := maximum91
  obtain ⟨x,n,p,q⟩ := hm.1
  refine ⟨m,⟨⟨tensor (load x),tensor_alt _,(tensor_norm _ (load_grade _)).trans
    ((load_norm _).trans n),p,q⟩,?_⟩,lo,hi⟩
  rintro z ⟨ψ,h,u,s,t⟩
  apply hm.2
  refine ⟨compress ψ,?_,?_,?_⟩
  · rw [← load_norm,← tensor_norm _ (load_grade _),tensor_compress ψ h]
    exact u
  · rw [P₁,tensor_compress ψ h,s]
  · rw [P₂,tensor_compress ψ h,t]

end Attack91
#print axioms Attack91.tensor91
#print axioms Attack91.traces91
#print axioms Attack91.tensorMaximum
