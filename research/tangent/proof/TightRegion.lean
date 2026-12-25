import SixCheck

noncomputable section
namespace SixCheck
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Attack91

/-- Only the part of Ten.Region strictly above the new cutoff remains. -/
theorem tight_iff :
    IsGreatest {q : ℝ | ∃ ψ : State, Alternating ψ ∧ normalized ψ ∧
        p₁ ψ = 7/54 ∧ p₂ ψ = q} (89/972) ↔
      ∀ x : Input, Region x → cutoff < L₄ x → 0 ≤ scalarDeficit x := by
  rw [Ten.final_iff]
  constructor
  · exact fun h x hx _ => h x hx
  intro h x hx
  obtain ⟨n,p,dg,_,s,_⟩ := hx.1
  apply (Ten.scalar_equiv x n p dg (orbitalK x) s).mpr
  by_contra! q
  have above := (at_or_above n p q.le).2 q
  exact q.not_ge ((Ten.scalar_equiv x n p dg (orbitalK x) s).mp (h x hx above))

end SixCheck
#check SixCheck.tight_iff
#print axioms SixCheck.tight_iff
