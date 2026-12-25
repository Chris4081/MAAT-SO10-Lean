import PhysicalRest
import ToPair

noncomputable section
namespace Rest
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 8500000

/-- Global in the chart. The frame need not be natural and unused
    orbitals are allowed. The score itself forces coverage in the only
    range where a violation could occur. -/
theorem even_bound (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (ev : EvenSupport x) : 972*P₂ x ≤ 89 := by
  by_contra! h
  exact h.not_ge (ToPair.upper x n p (match_cover x n p h.le ev))

theorem twins_bound (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (tw : ∀ i, ∃ j, j ≠ i ∧ Twins x i j) : 972*P₂ x ≤ 89 := by
  by_contra! h
  exact h.not_ge (ToPair.upper x n p (RestPair.permute x (covered_support x n p h.le) tw))

theorem obstruction (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (hi : 89 < 972*P₂ x) :
    (∃ i : Orb, ∀ j, j ≠ i → ¬Twins x i j) ∧
    ∃ A B : Finset Orb, load x A ≠ 0 ∧ load x B ≠ 0 ∧
      ((A ∩ B).card = 1 ∨ (A ∩ B).card = 3) := by
  have bad : ¬ EvenSupport x := fun ev => hi.not_ge (even_bound x n p ev)
  have miss : ¬ ∀ i, ∃ j, j ≠ i ∧ Twins x i j := fun th => hi.not_ge (twins_bound x n p th)
  push Not at miss
  refine ⟨miss,?_⟩
  unfold EvenSupport at bad
  push Not at bad
  obtain ⟨A,B,a,b,g⟩ := bad
  have ha : A.card = 4 := by by_contra d; exact a (load_grade x A d)
  have h : (A ∩ B).card ≤ A.card := Finset.card_le_card Finset.inter_subset_left
  exact ⟨A,B,a,b,by omega⟩

theorem tensor_odd (ψ : State) (alt : Alternating ψ) (n : normalized ψ)
    (p : p₁ ψ = 7/54) (hi : 89 < 972*p₂ ψ) (U : Matrix10) (hu : Unitary16.Unitary U) :
    let x := Cut16.move U (compress ψ)
    Covered x ∧ (∃ i : Orb, ∀ j, j ≠ i → ¬Twins x i j) ∧
    ∃ A B : Finset Orb, load x A ≠ 0 ∧ load x B ≠ 0 ∧
      ((A ∩ B).card = 1 ∨ (A ∩ B).card = 3) := by
  intro x
  have nx : N x = 1 := by
    rw [show N x = N (compress ψ) from Cut16.norm_preserved U hu _,
      N,← load_norm,← tensor_norm _ (load_grade _),tensor_compress ψ alt];exact n
  have px : P₁ x = 7/54 := by
    rw [show P₁ x = P₁ (compress ψ) from (Cut16.unchanged U hu _).1,P₁,tensor_compress ψ alt,p]
  have qx : 89 < 972*P₂ x := by
    rw [show P₂ x = P₂ (compress ψ) from (Cut16.unchanged U hu _).2,P₂,tensor_compress ψ alt]
    exact hi
  exact ⟨covered_support x nx px qx.le,obstruction x nx px qx⟩

theorem star_even : EvenSupport starState := by
  have supp (A : Finset Orb) (a : load starState A ≠ 0) : ∃ i, PairLift.blade i = A := by
    by_contra! none
    rw [←phStar,phLoaded] at a
    exact a (phOutside _ _ _ none)
  have e : ∀ i j, (PairLift.blade i ∩ PairLift.blade j).card % 2 = 0 := by decide +kernel
  intro A B a b
  obtain ⟨i,rfl⟩ := supp A a
  obtain ⟨j,rfl⟩ := supp B b
  exact e i j

theorem parity_iff :
    IsGreatest {q : ℝ | ∃ ψ : State, Alternating ψ ∧ normalized ψ ∧
        p₁ ψ = 7/54 ∧ p₂ ψ = q} (89/972) ↔
    ∃ x : Input, N x = 1 ∧ P₁ x = 7/54 ∧ Ten.Maximal x ∧ EvenSupport x := by
  refine (tensor_iff.trans global_iff.symm).trans ?_
  constructor
  · intro mx
    refine ⟨starState,star_data.1.1,star_data.1.2.1,?_,star_even⟩
    intro y ny py
    have le : P₂ y ≤ 89/972 := mx.2 ⟨y,ny,py,rfl⟩
    linarith only [star_data.2,le]
  rintro ⟨x,n,p,mx,ev⟩
  have cap := even_bound x n p ev
  have lo := mx starState star_data.1.1 star_data.1.2.1
  refine ⟨⟨x,n,p,by linarith only [lo,star_data.2,cap]⟩,?_⟩
  rintro z ⟨y,ny,py,rfl⟩
  exact (mx y ny py).trans (by linarith only [cap])

end Rest
#check Rest.even_bound
#print axioms Rest.even_bound
#check Rest.twins_bound
#print axioms Rest.twins_bound
#check Rest.obstruction
#print axioms Rest.obstruction
#check Rest.tensor_odd
#print axioms Rest.tensor_odd
#check Rest.star_even
#print axioms Rest.star_even
#check Rest.parity_iff
#print axioms Rest.parity_iff
