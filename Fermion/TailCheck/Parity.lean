import TailCheck.Occupation
noncomputable section
namespace MAAT.Fock.Cap.AB
open MAAT.Cone MAAT.Heavy MAAT.Fock.Tail MAAT.Fock.Cut MAAT.Fock.Rigidity MAAT.Fermion
set_option maxHeartbeats 6200000
set_option maxRecDepth 8192
lemma occ_affine (X : Four) (n : N X=1) (a b c d k : ℝ)
    (test : ∀ i j : ℕ, j ≤ 1 → i+j ≤ 4 →
        a*i + b*j + c*((i+j)%2:ℕ) + d*(i:ℝ)^2 ≤ k) :
    a*q5 X+b*T X 0 0+c*O X+d*moment5 X ≤ k := by
  have mu : ∑ s, measure4 X s = 1 := by
    simpa only [measure4,pow_two,en,br] using (amp_norm X).trans n
  conv_rhs => rw [← mul_one k,← mu]
  simp only [occ_odd,occ_first,occ_mass,moment5,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro s _
  by_cases h : amp0 X s=0
  · simp [measure4,h]
  have z := occ_level X s h
  have lim : hit 0 s ≤ 1 := by unfold hit;split <;> decide
  have p : isOdd4 s = ((n5 s+hit 0 s)%2:ℕ) := by
    unfold isOdd4
    split
    · rw [show (n5 s+hit 0 s)%2=1 by omega]; norm_num
    · rw [show (n5 s+hit 0 s)%2=0 by omega]; norm_num
  rw [p]
  simp only [← mul_assoc,← add_mul]
  exact mul_le_mul_of_nonneg_right (test _ _ lim (by omega)) (sq_nonneg _)
theorem parity5 (X : Four) (n : N X=1) :
    let q := q5 X
    let e := T X 0 0
    let o := O X
    let R := moment5 X
    R ≤ 4*q-3*|o-e| ∧ R ≤ 8+2*q-4*(o+e)-|o-e| ∧
    q ≤ R ∧ 3*q-2 ≤ R ∧ 5*q-6 ≤ R ∧
    2*q-min (o+e) (2-o-e) ≤ R ∧ 4*q-4+|o-e| ≤ R ∧
    6*q-8-min (o+e) (2-o-e) ≤ R ∧ q+o+e ≤ 4 := by
  have aux (a b c d k : ℝ)
      (u : 0 ≤ k) (v : a+c+d ≤ k) (w : 2*a+4*d ≤ k) (x : 3*a+c+9*d ≤ k)
      (y : 4*a+16*d ≤ k) (z : b+c ≤ k) (r : a+b+d ≤ k)
      (s : 2*a+b+c+4*d ≤ k) (t : 3*a+b+9*d ≤ k) :=
    occ_affine X n a b c d k (by
      intro i j hj h
      have hi : i ≤ 4 := by omega
      interval_cases j <;> interval_cases i <;> norm_num <;> linarith)
  try dsimp only
  have e1 := aux (-4) (-3) 3 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e2 := aux (-4) (3) (-3) (1) (0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e3 := aux (-2) (3) (5) (1) (8) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e4 := aux (-2) (5) (3) (1) (8) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e5 := aux (1) (0) (0) (-1) (0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e6 := aux (3) (0) (0) (-1) (2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e7 := aux (5) (0) (0) (-1) (6) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e8 := aux (2) (-1) (-1) (-1) (0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e9 := aux (2) (1) (1) (-1) (2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e10 := aux (4) (1) (-1) (-1) (4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e11 := aux (4) (-1) (1) (-1) (4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e12 := aux (6) (-1) (-1) (-1) (8) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e13 := aux (6) (1) (1) (-1) (10) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e14 := aux (1) (1) (1) (0) (4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rcases le_total (O X) (T X 0 0) with u|u
  · rw [abs_of_nonpos (sub_nonpos.mpr u),min_def]
    split <;> refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr u),min_def]
    split <;> refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith
end MAAT.Fock.Cap.AB
#print axioms MAAT.Fock.Cap.AB.parity5
