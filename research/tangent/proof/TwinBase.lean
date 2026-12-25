import Ten.Final

noncomputable section
namespace Rest
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 8500000

def Twins (x : Input) (i j : Orb) := ∀ A : Finset Orb, load x A ≠ 0 → (i ∈ A ↔ j ∈ A)

def EvenSupport (x : Input) := ∀ A B : Finset Orb,
  load x A ≠ 0 → load x B ≠ 0 → (A ∩ B).card % 2 = 0

def Covered (x : Input) := ∀ i : Orb, ∃ A : Finset Orb, load x A ≠ 0 ∧ i ∈ A

theorem covered_support (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (q : 89 ≤ 972*P₂ x) : Covered x := by
  have w : 31/27 ≤ W x := by unfold W; linarith only [q,Attack91.score x n p]
  intro i
  have h := (uniform_floor x n w i).1
  by_contra! empty
  have z : t x i = 0 := by
    rw [t,CPair.occ_sum]
    refine Finset.sum_eq_zero fun A _ => ?_
    by_cases ha : i ∈ A
    · have h0 : load x A = 0 := by by_contra ne;exact empty A ne ha
      simp [h0]
    simp [ha]
  linarith only [h,z]

end Rest
#check Rest.covered_support
#print axioms Rest.covered_support
