import TwinFlip

noncomputable section
namespace Rest
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 8500000

/-- With no twin for i, words missing i have average size 9/2 but
    each such word has size at most 4. -/
theorem twins (x : Input) (cov : Covered x) (ev : EvenSupport x) (i : Orb) :
    ∃ j, j ≠ i ∧ Twins x i j := by
  by_contra absent
  have cap (A) (ha : A ∈ avoid x i) : A.card ≤ 4 := by
    obtain ⟨h,a⟩ := (in_avoid ..).mp ha
    have d := fourth x ev h
    have b : A.card ≤ 10 := Finset.card_le_univ A
    have ne : A.card ≠ 8 := fun e => absent (eight x ev h e i a)
    omega
  have nn : 0 < (avoid x i).card := Finset.card_pos.mpr
    ⟨∅,(in_avoid ..).mpr ⟨word_empty x,by simp⟩⟩
  let R := Finset.univ.erase i
  have c : R.card = 9 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ];rfl
  have e : (∑ j ∈ R, 2 * ∑ A ∈ avoid x i, if j ∈ A then 1 else 0 : ℕ) =
      9*(avoid x i).card := by
    have h (j) (hj : j ∈ R) := half x cov i j
      (fun he => absent ⟨j,(Finset.mem_erase.mp hj).1,he⟩)
    rw [Finset.sum_congr rfl h,Finset.sum_const,c,smul_eq_mul]
  rw [←Finset.mul_sum,Finset.sum_comm] at e
  have t : (∑ A ∈ avoid x i, ∑ j ∈ R, if j ∈ A then 1 else 0 : ℕ) ≤
      (avoid x i).card * 4 := by
    calc
      _ ≤ ∑ _A ∈ avoid x i, 4 := by
        refine Finset.sum_le_sum (fun A ha => ?_)
        rw [Finset.sum_ite_mem,Finset.sum_const,smul_eq_mul,mul_one]
        exact (Finset.card_le_card Finset.inter_subset_right).trans (cap A ha)
      _ = _ := by simp
  omega

theorem twin_above (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (q : 89 ≤ 972*P₂ x) (ev : EvenSupport x) (i : Orb) :
    ∃ j, j ≠ i ∧ Twins x i j ∧ t x i = t x j := by
  obtain ⟨j,hj,h⟩ := twins x (covered_support x n p q) ev i
  refine ⟨j,hj,h,?_⟩
  rw [t,t,CPair.occ_sum,CPair.occ_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  by_cases a : load x A = 0
  · simp [a]
  simp only [h A a]

end Rest
#check Rest.twins
#print axioms Rest.twins
#check Rest.twin_above
#print axioms Rest.twin_above
