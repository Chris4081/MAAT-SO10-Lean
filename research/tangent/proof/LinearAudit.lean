import JointPrice
noncomputable section
namespace Audit
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single Rest BasisF Finset LinearF
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6500000
set_option maxRecDepth 3500


theorem improved_cost (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (b : 89 < 972*P₂ x) :
    (972*P₂ x-89)/54000000 < oneMass x ∧ (972*P₂ x-89)/15000000000 < maxOne x := by
  rcases le_or_gt (972*P₂ x) 89.5 with z0|v0
  · have s := protect x n p 25 (by norm_num) (Or.inl ⟨rfl,b⟩)
    constructor
    · by_contra! h
      have u := mass_route x n p b _ (1/274000) (by norm_num) (by norm_num) s
        (by linarith only [h,z0])
      exact u.not_ge h
    · by_contra! h
      have u := peak_route x n p b _ (1/170000) (by norm_num) (by norm_num) s
        (by norm_num) (by linarith only [h,z0])
      exact u.not_ge h
  rcases le_or_gt (972*P₂ x) 90 with z1|v1
  · have s := protect x n p 22 (by norm_num) (Or.inr (Or.inl ⟨rfl,v0⟩))
    constructor
    · by_contra! h
      have u := mass_route x n p b _ (1/210000) (by norm_num) (by norm_num) s
        (by linarith only [h,z1])
      exact u.not_ge h
    · by_contra! h
      have u := peak_route x n p b _ (1/122400) (by norm_num) (by norm_num) s
        (by norm_num) (by linarith only [h,z1])
      exact u.not_ge h
  rcases le_or_gt (972*P₂ x) 90.5 with z2|v2
  · have s := protect x n p 20 (by norm_num) (Or.inr (Or.inr (Or.inl ⟨rfl,v1⟩)))
    constructor
    · by_contra! h
      have u := mass_route x n p b _ (1/172000) (by norm_num) (by norm_num) s
        (by linarith only [h,z2])
      exact u.not_ge h
    · by_contra! h
      have u := peak_route x n p b _ (1/98000) (by norm_num) (by norm_num) s
        (by norm_num) (by linarith only [h,z2])
      exact u.not_ge h
  have z3 : 972*P₂ x ≤ 90.69808 := (unrestrictedTight x n p).le
  · have s := protect x n p 18 (by norm_num) (Or.inr (Or.inr (Or.inr ⟨rfl,v2⟩)))
    constructor
    · by_contra! h
      have u := mass_route x n p b _ (1/140000) (by norm_num) (by norm_num) s
        (by linarith only [h,z3])
      exact u.not_ge h
    · by_contra! h
      have u := peak_route x n p b _ (1/90000) (by norm_num) (by norm_num) s
        (by norm_num) (by linarith only [h,z3])
      exact u.not_ge h

theorem tensor_bounds (ψ : State) (alt : Alternating ψ) (n : normalized ψ)
    (p : p₁ ψ = 7/54) (t : ℝ) (b : 89 < t) (u : t ≤ 972*p₂ ψ) :
    ∀ U : Matrix10, Unitary16.Unitary U →
      let x := Cut16.move U (compress ψ)
      (t-89)/54000000 < oneMass x ∧ ∃ A B : Tile, (A ∩ B).card = 1 ∧
        (t-89)/15000000000 < ‖load x A‖^2 * ‖load x B‖^2 := by
  intro U hu x
  obtain ⟨nx,px,g⟩ := transport ψ alt n p U hu
  have v : t ≤ 972*P₂ x := by rw [show P₂ x = _ from g];exact u
  obtain ⟨f,h⟩ := improved_cost x nx px (b.trans_le v)
  obtain ⟨⟨A,B⟩,_,e⟩ := exists_mem_eq_sup' univ_nonempty (Single.term x)
  change maxOne x = _ at e
  rw [e] at h
  refine ⟨by linarith only [f,v],?_⟩
  simp only [Single.term] at h
  split at h
  · exact ⟨A,B,by assumption,by linarith only [h,v]⟩
  linarith only [h,b,v]

end Audit
#check Audit.improved_cost
#print axioms Audit.improved_cost
#check Audit.tensor_bounds
#print axioms Audit.tensor_bounds
