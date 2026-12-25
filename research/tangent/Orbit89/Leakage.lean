import Orbit89.Recover

/- Quantitative stability of the leading four-dimensional subspace.
   The estimate holds even in degenerate natural eigenbases without
   dividing by a spectral gap. It controls the frame, not the state. -/
noncomputable section
namespace Orbit89
open Paper16 Purity16 Matrix Finset NaturalOrbitals DeletionFock16
set_option maxHeartbeats 3200000

theorem top_loss (t a : Orb → ℝ) (nn : ∀ i, 0 ≤ a i)
    (hi : ∀ i, a i ≤ 1) (tr : ∑ i, a i = 4) :
    (2/9) * (∑ j, a (last j)) ≤
      (∑ i, t (first i)) - (∑ k, a k * t k) +
        (9/4) * ∑ k, (t k-Dual89.reference k)^2 := by
  have above : (5/9) * ∑ i, (1-a (first i)) ≤
      (∑ i, t (first i)) - (∑ i, a (first i) * t (first i)) +
        (9/4)*∑ i, (t (first i) - Dual89.reference (first i))^2 := by
    rw [mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have r : Dual89.reference (first i) = 2/3 :=
      if_pos (show (first i).val < 4 by revert i; decide)
    rw [r]
    linarith only [sq_nonneg ((3/2)*(t (first i) - 2/3)+(1-a (first i))/3),
      mul_nonneg (nn (first i)) (sub_nonneg.mpr (hi (first i)))]
  have below : (1/3) * ∑ j, a (last j) ≥
      (∑ j, a (last j) * t (last j)) -
        (9/4)*∑ j, (t (last j) - Dual89.reference (last j))^2 := by
    rw [mul_sum,mul_sum,← sum_sub_distrib]
    apply sum_le_sum
    intro j _
    have r : Dual89.reference (last j) = 2/9 :=
      if_neg (show ¬ (last j).val < 4 by revert j; decide)
    rw [r]
    linarith only [sq_nonneg ((3/2)*(t (last j) - 2/9)-a (last j)/3),
      mul_nonneg (nn (last j)) (sub_nonneg.mpr (hi (last j)))]
  rw [split_ten] at tr
  have q : ∑ i, (1-a (first i)) = ∑ j, a (last j) := by
    rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    norm_num
    linarith only [tr]
  rw [q] at above
  rw [split_ten,split_ten]
  linarith only [above,below]

theorem mass_cost (W : Matrix Orb Orb ℂ) (h : Wᴴ * W = 1) (t : Orb → ℝ) :
    (2/9) * leakage W ≤
      (∑ i, t (first i)) - (∑ i, ∑ k, ‖W (first i) k‖^2 * t k) +
        (9/4) * ∑ k, (t k-Dual89.reference k)^2 := by
  have hi (k : Orb) : topMass W k ≤ 1 := by
    have c := column_mass W h k
    rw [split_ten] at c
    exact (le_add_of_nonneg_right (b:=∑ i, ‖W (last i) k‖^2)
      (sum_nonneg fun _ _ => sq_nonneg _)).trans_eq c
  have row (i : Orb) : ∑ k, ‖W i k‖ ^ 2 = 1 := by
    have d := column_mass Wᴴ (by rw [conjTranspose_conjTranspose,Matrix.mul_eq_one_comm.mp h]) i
    simpa [conjTranspose_apply] using d
  have tr : ∑ k, topMass W k = 4 := by
    unfold topMass
    rw [sum_comm]
    simp [row]
  have q := top_loss t (topMass W) (fun _ => sum_nonneg fun _ _ => sq_nonneg _) hi tr
  rw [sum_comm]
  simpa only [topMass,leakage,sum_mul] using q

theorem frame_leakage (x : Input) (n : ∑ i, ‖x i‖ ^2 = 1) (p : P₁ x = 7/54)
    (U V : Orbit16.Matrix10) (hu : Unitary16.Unitary U)
    (hv : Unitary16.Unitary V) (diag : rho (tensor (load (Cut16.move V x))) =
      diagonal (fun i => ((Attack91.spectrum x i / 4 : ℝ) : ℂ))) :
    leakage (Matrix.of U * (Matrix.of V)ᴴ) ≤
      9 * (8/3 - FourCut.occupation (load (Cut16.move U x))) := by
  let W := Matrix.of U * (Matrix.of V)ᴴ
  have unit : Wᴴ * W = 1 := by
    unfold W
    rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,
      ← Matrix.mul_assoc (Matrix.of U)ᴴ,unitary_columns _ hu,Matrix.one_mul,
      Matrix.mul_eq_one_comm.mp (unitary_columns _ hv)]
  have z : (2/9) * leakage W ≤ Attack91.L₄ x - FourCut.occupation (load (Cut16.move U x)) +
      (9/4) * Dual89.distanceSq x := by
    simp only [FourCut.occupation,transformed x U V hu hv diag]
    exact mass_cost W unit (Attack91.spectrum x)
  change leakage W ≤ _
  linarith only [z,(Dual89.variance x n p).1,occupation_le x U hu]

end Orbit89
#check Orbit89.top_loss
#print axioms Orbit89.top_loss
#check Orbit89.mass_cost
#print axioms Orbit89.mass_cost
#check Orbit89.frame_leakage
#print axioms Orbit89.frame_leakage
