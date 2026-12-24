import FermionGeometry.Cut16

/-! Equality rigidity at the level of joint occupations.
    No basis choice, symmetry of p or division by a possible zero is needed. -/
namespace GlobalRigidity
open Purity16 Finset

/-- Unequal occupations cannot occur together, or both be absent. -/
theorem complementary (t : Orb → ℝ) (p : Orb → Orb → ℝ)
    (pn : ∀ i j, 0 ≤ p i j)
    (pair : ∀ i j, 0 ≤ 1 - t i - t j + p i j)
    (stationary : ∀ i j, i ≠ j → (t i - t j) * (1 - t i - t j + 2 * p i j) = 0)
    (i j : Orb) (ne : t i ≠ t j) : t i + t j = 1 ∧ p i j = 0 := by
  have eq := (mul_eq_zero.mp (stationary i j (fun e => ne (congrArg t e)))).resolve_left
    (sub_ne_zero.mpr ne)
  constructor <;> linarith only [eq,pn i j,pair i j]

/-- At four particles in ten orbitals, two unequal positive occupation
    classes would require at least ten units of rescaled row mass, but have eight. -/
theorem classify (t : Orb → ℝ) (p : Orb → Orb → ℝ)
    (tn : ∀ i, 0 ≤ t i)
    (tr : ∑ i, t i = 4)
    (row : ∀ i, ∑ k, p i k = 4 * t i)
    (pn : ∀ i j, 0 ≤ p i j)
    (pair : ∀ i j, 0 ≤ 1 - t i - t j + p i j)
    (stationary : ∀ i j, i ≠ j → (t i - t j) * (1 - t i - t j + 2 * p i j) = 0)
    (cover : ∀ i j k, t k ≤ p i k + p j k + (1 - t i - t j + p i j)) :
    (∀ i, t i = 2/5) ∨ ∀ i, t i = 0 ∨ t i = 1 := by
  have comp := complementary t p pn pair stationary
  by_cases flat : ∀ i j, t i = t j
  · left
    intro i
    have e : ∑ _k : Orb, t i = 4 := (sum_congr rfl fun k _ => flat i k).trans tr
    simp [Orb] at e
    linarith
  right
  push_neg at flat
  obtain ⟨a,b,hab⟩ := flat
  intro i
  by_contra! h
  obtain ⟨j,hij⟩ : ∃ j, t i ≠ t j := by
    by_cases ha : t i = t a
    · exact ⟨b,by rwa [ha]⟩
    exact ⟨a,ha⟩
  obtain ⟨ts,z⟩ := comp i j hij
  have hi : 0 < t i := (tn i).lt_of_ne h.1.symm
  have hj : 0 < t j := (tn j).lt_of_ne (by intro eq; apply h.2; linarith only [ts,eq])
  have each (k : Orb) : t i * t j ≤ p i k * t j + p j k * t i := by
    by_cases hki : t k = t i
    · have zk := (comp j k (by rw [hki]; exact hij.symm)).2
      rw [zk, zero_mul, add_zero]
      exact mul_le_mul_of_nonneg_right (by linarith only [cover i j k,ts,z,zk,hki]) hj.le
    · obtain ⟨s',z'⟩ := comp i k (Ne.symm hki)
      rw [z', zero_mul, zero_add,mul_comm (t i)]
      exact mul_le_mul_of_nonneg_right (by linarith only [cover i j k,ts,z,s',z']) hi.le
  have tot := sum_le_sum (s := univ) (fun k _ => each k)
  rw [sum_add_distrib, ← sum_mul univ (p i), ← sum_mul univ (p j), row, row] at tot
  simp only [sum_const,card_univ,Orb,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at tot
  nlinarith only [tot,mul_pos hi hj]

#print axioms complementary
#print axioms classify
end GlobalRigidity
