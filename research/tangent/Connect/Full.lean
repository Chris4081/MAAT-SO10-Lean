import Connect.Challenger
noncomputable section
namespace Connect
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89
set_option maxHeartbeats 6000000

theorem tensor_iff :
    IsGreatest {q : ℝ | ∃ ψ : State, Alternating ψ ∧ normalized ψ ∧
        p₁ ψ = 7/54 ∧ p₂ ψ = q} (89/972) ↔ ¬ ∃ x : Input, Survives x := by
  rw [← global_iff]
  have transport (q : ℝ) :
      (∃ ψ : State, Alternating ψ ∧ normalized ψ ∧ p₁ ψ = 7/54 ∧ p₂ ψ = q) ↔
      (∃ x : Input, N x = 1 ∧ P₁ x = 7/54 ∧ P₂ x = q) := by
    constructor
    · rintro ⟨ψ,h,u,s,t⟩
      refine ⟨compress ψ,?_,?_,?_⟩
      · rw [N,← load_norm,← tensor_norm _ (load_grade _),tensor_compress ψ h]; exact u
      · rw [P₁,tensor_compress ψ h,s]
      · rw [P₂,tensor_compress ψ h,t]
    · rintro ⟨x,n,p,t⟩
      exact ⟨tensor (load x),tensor_alt _,(tensor_norm _ (load_grade _)).trans
        ((load_norm _).trans n),p,t⟩
  unfold Optimum
  rw [show {q : ℝ | ∃ ψ : State, Alternating ψ ∧ normalized ψ ∧
        p₁ ψ = 7/54 ∧ p₂ ψ = q} = {q : ℝ | ∃ x : Input, N x = 1 ∧
        P₁ x = 7/54 ∧ P₂ x = q} from Set.ext transport]

theorem tensor_ledger (ψ : State) (alt : Alternating ψ) (n : normalized ψ)
    (p : p₁ ψ = 7/54) (off : ¬ Hits (compress ψ)) (U : Matrix10)
    (hu : Nearest (compress ψ) U) (near : gapSq (compress ψ) U ≤ 0.009604) :
    ∃ (V : Matrix10) (u : Input), Unitary16.Unitary V ∧ N u = 1 ∧ Normal u ∧
      compress (Unitary16.act U ψ) = line starState u (Real.sqrt (gapSq (compress ψ) U)) ∧
      let z := load (compress (Unitary16.act V ψ))
      let g := gapSq (compress ψ) U
      CPair.Diagonal z ∧ CPair.occ z = Attack91.spectrum (compress ψ) ∧
      972*p₂ ψ-89 = 27*(required z-totalCost z) ∧
      g ≤ 4200*distanceSq (compress ψ) + 4050*(totalCost z-required z) ∧
      g*(0.1+margin u) ≤ 9*(totalCost z-required z) := by
  have nx : N (compress ψ) = 1 := by
    rw [N,← load_norm,← tensor_norm _ (load_grade _),tensor_compress ψ alt];exact n
  have px : P₁ (compress ψ) = 7/54 := by rw [P₁,tensor_compress ψ alt,p]
  have ledger := signed_ledger (compress ψ) nx px U hu off near
  unfold Cut16.move P₂ at ledger
  rw [tensor_compress ψ alt] at ledger
  exact ledger

end Connect
#check Connect.tensor_iff
#print axioms Connect.tensor_iff
#check Connect.tensor_ledger
#print axioms Connect.tensor_ledger
