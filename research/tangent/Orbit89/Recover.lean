import Dual89.Variance

/- Quantitative Ky Fan comparison for arbitrary complex orbital rotations.
   No strict spectral gap is assumed. The first four axes of an arbitrary
   frame can attain 8/3 only at the reference spectrum. -/
noncomputable section
namespace Orbit89
open Paper16 Purity16 Matrix Finset NaturalOrbitals DeletionFock16
open scoped ComplexConjugate
set_option maxHeartbeats 3200000

theorem top_weight (t a : Orb → ℝ) (o : Antitone t) (nn : ∀ i, 0 ≤ a i)
    (hi : ∀ i, a i ≤ 1) (tr : ∑ i, a i = 4) :
    (∑ k, a k * t k) + (t 3-t 4) * ∑ j, a (last j) ≤ ∑ i, t (first i) := by
  have above : (∑ i, a (first i) * t (first i)) +
      t 3 * (4 - ∑ i, a (first i)) ≤ ∑ i, t (first i) := by
    have q := Finset.sum_nonneg (s:=univ) (fun (i : Fin 4) _ =>
      mul_nonneg (sub_nonneg.mpr (hi (first i)))
        (sub_nonneg.mpr (o (show first i ≤ (3:Orb) by revert i; decide))))
    simp only [sub_mul,mul_sub,one_mul,sum_sub_distrib,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,← Finset.sum_mul] at q
    linarith only [q]
  have below : (∑ j, a (last j) * t (last j)) ≤ t 4 * ∑ j, a (last j) := by
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [mul_comm (a _)]
    exact mul_le_mul_of_nonneg_right (o (show (4:Orb) ≤ last j by revert j; decide)) (nn _)
  rw [split_ten] at tr ⊢
  rw [show 4 - ∑ i, a (first i) = ∑ i, a (last i) by linarith only [tr]] at above
  linarith only [above,below]

theorem column_mass (A : Matrix Orb Orb ℂ) (h : Aᴴ * A = 1) (k : Orb) :
    ∑ i, ‖A i k‖ ^ 2 = 1 := by
  have d := congrArg (fun M : Matrix Orb Orb ℂ => M k k) h
  simp only [Matrix.mul_apply,conjTranspose_apply,Complex.star_def,one_apply_eq] at d
  apply Complex.ofReal_injective
  rw [Complex.ofReal_one,← d,Complex.ofReal_sum]
  exact sum_congr rfl fun i _ => by rw [Complex.sq_norm,← Complex.mul_conj,mul_comm]

def topMass (W : Matrix Orb Orb ℂ) (k : Orb) := ∑ i, ‖W (first i) k‖ ^ 2

def leakage (W : Matrix Orb Orb ℂ) := ∑ j, topMass W (last j)

theorem leakage_nonnegative (W : Matrix Orb Orb ℂ) : 0 ≤ leakage W :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem fan (W : Matrix Orb Orb ℂ) (h : Wᴴ * W = 1) (t : Orb → ℝ) (o : Antitone t) :
    (∑ i, ∑ k, ‖W (first i) k‖^2 * t k) + (t 3-t 4) * leakage W ≤ ∑ i, t (first i) := by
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
  have q := top_weight t (topMass W) o (fun _ => sum_nonneg fun _ _ => sq_nonneg _) hi tr
  rw [sum_comm]
  simpa only [topMass,leakage,sum_mul] using q

theorem unitary_columns (U : Orbit16.Matrix10) (hu : Unitary16.Unitary U) :
    (Matrix.of U)ᴴ * Matrix.of U = 1 := by
  ext i j
  rw [Matrix.one_apply]
  exact hu i j

theorem transformed (x : Input) (U V : Orbit16.Matrix10) (hu : Unitary16.Unitary U)
    (hv : Unitary16.Unitary V) (diag : rho (tensor (load (Cut16.move V x))) =
      diagonal (fun i => ((Attack91.spectrum x i / 4 : ℝ) : ℂ))) (i : Orb) :
    CPair.occ (load (Cut16.move U x)) i =
      ∑ k, ‖(Matrix.of U * (Matrix.of V)ᴴ) i k‖^2 * Attack91.spectrum x k := by
  let W := Matrix.of U * (Matrix.of V)ᴴ
  have eq : rho (tensor (load (Cut16.move U x))) =
      W * diagonal (fun i => ((Attack91.spectrum x i / 4 : ℝ) : ℂ)) * Wᴴ := by
    rw [← diag,Cut16.transform,Cut16.transform,covariance _ hu,covariance _ hv]
    unfold W
    rw [conjTranspose_mul,conjTranspose_conjTranspose]
    have cancel (A : Matrix Orb Orb ℂ) : (Matrix.of V)ᴴ * (Matrix.of V * A) = A := by
      rw [← Matrix.mul_assoc,unitary_columns _ hv,Matrix.one_mul]
    change Matrix.of U * rho (tensor (load x)) * (Matrix.of U)ᴴ =
      Matrix.of U * (Matrix.of V)ᴴ *
      (Matrix.of V * rho (tensor (load x)) * (Matrix.of V)ᴴ) *
        (Matrix.of V * (Matrix.of U)ᴴ)
    simp only [Matrix.mul_assoc,cancel]
  rw [CPair.occ_diagonal _ (load_grade _)]
  change 4*(rho (tensor (load (Cut16.move U x))) i i).re = _
  rw [eq,Matrix.mul_apply,Complex.re_sum,Finset.mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_diagonal,conjTranspose_apply,Complex.star_def,mul_right_comm,Complex.mul_conj,
    ← Complex.ofReal_mul,Complex.ofReal_re,← Complex.sq_norm]
  unfold W
  ring

theorem frame_penalty (x : Input) (U V : Orbit16.Matrix10) (hu : Unitary16.Unitary U)
    (hv : Unitary16.Unitary V) (diag : rho (tensor (load (Cut16.move V x))) =
      diagonal (fun i => ((Attack91.spectrum x i / 4 : ℝ) : ℂ))) :
    FourCut.occupation (load (Cut16.move U x)) +
      (Attack91.spectrum x 3 - Attack91.spectrum x 4) *
        leakage (Matrix.of U * (Matrix.of V)ᴴ) ≤ Attack91.L₄ x := by
  let W := Matrix.of U * (Matrix.of V)ᴴ
  have unit : Wᴴ * W = 1 := by
    unfold W
    rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,
      ← Matrix.mul_assoc (Matrix.of U)ᴴ,unitary_columns _ hu,Matrix.one_mul,
      Matrix.mul_eq_one_comm.mp (unitary_columns _ hv)]
  simp only [FourCut.occupation,transformed x U V hu hv diag]
  exact fan W unit (Attack91.spectrum x) (Attack91.ordered x)

theorem occupation_le (x : Input) (U : Orbit16.Matrix10) (hu : Unitary16.Unitary U) :
    FourCut.occupation (load (Cut16.move U x)) ≤ Attack91.L₄ x := by
  obtain ⟨V,hv,d⟩ := Attack91.align x
  have o := Attack91.ordered x (show (3:Orb) ≤ 4 by decide)
  exact (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr o)
    (leakage_nonnegative _))).trans (frame_penalty x U V hu hv d)

theorem recover_L (x : Paper16.Input) (n : ∑ i, ‖x i‖ ^2 = 1) (p : Paper16.P₁ x = 7/54)
    (U : Orbit16.Matrix10) (hu : Unitary16.Unitary U)
    (l : FourCut.occupation (Purity16.load (Cut16.move U x)) = 8/3) : Attack91.L₄ x = 8/3 :=
  le_antisymm (Dual89.variance x n p).2 (l.symm.trans_le (occupation_le x U hu))

end Orbit89
#check Orbit89.top_weight
#print axioms Orbit89.top_weight
#check Orbit89.column_mass
#print axioms Orbit89.column_mass
#check Orbit89.leakage_nonnegative
#print axioms Orbit89.leakage_nonnegative
#check Orbit89.fan
#print axioms Orbit89.fan
#check Orbit89.unitary_columns
#print axioms Orbit89.unitary_columns
#check Orbit89.transformed
#print axioms Orbit89.transformed
#check Orbit89.frame_penalty
#print axioms Orbit89.frame_penalty
#check Orbit89.occupation_le
#print axioms Orbit89.occupation_le
#check Orbit89.recover_L
#print axioms Orbit89.recover_L
