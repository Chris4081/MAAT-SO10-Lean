import Seven.GramPair
noncomputable section
namespace Seven
open Ten FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6500000

/- Seven neighboring coefficients with the exterior sign and the actual
   affine Euler weight. Coordinates indexed by the triple vanish. -/
def weightedRow (x : Input) (k : ℝ) (A : Finset Orb) : V Orb :=
  WithLp.toLp 2 fun i =>
    ((W x - (1-k/9)*(occSum x (insert i A)-56/27) : ℝ) : ℂ) * take i (load x) A

theorem weightedRow_eq (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (k : ℝ) (s : Slope x k) (A : Finset Orb) :
    weightedRow x k A = conj (DeletionFock16.phase Aᶜ) • dualRow x Aᶜ := by
  ext i : 1
  exact (dualRowPhase x n p dg k s A i).symm

theorem dualApply (x : Input) (S : Finset Orb) (v : V Orb) :
    ⟪dualRow x S,v⟫_ℂ = create v (CPair.make (CPair.polar (load x)) (load x)) S := by
  simp only [PiLp.inner_apply,RCLike.inner_apply,dualRow,PiLp.toLp_apply,create,
    LinearMap.sum_apply,LinearMap.smul_apply,eval_sum,PiLp.smul_apply,smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [starRingEnd_self_apply]

theorem jointRows (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (k : ℝ) (s : Slope x k) (A : Finset Orb) (a : A.card = 3)
    (v : V Orb) :
    ‖v‖^2 * ‖⟪weightedRow x k A,v⟫_ℂ‖^2 ≤
      pairReserve x Aᶜ v * fourReserve x Aᶜ v := by
  have card : Aᶜ.card = 7 := by rw [Finset.card_compl,a];decide
  rw [weightedRow_eq x n p dg k s A,inner_smul_left,starRingEnd_self_apply,
    norm_mul,DeletionFock16.phase_norm,one_mul,dualApply]
  exact topJoint x Aᶜ card v

theorem dualJoint (x : Input) (S : Finset Orb) (card : S.card = 7) :
    (‖dualRow x S‖^2)^3 ≤ pairReserve x S (dualRow x S) * fourReserve x S (dualRow x S) := by
  have h := topJoint x S card (dualRow x S)
  rw [← dualApply,inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _)] at h
  linarith only [h]

theorem pairGap (x : Input) (S : Finset Orb) (card : S.card = 7) :
    (‖dualRow x S‖^2)^2 +
        ‖hitPair (dualRow x S) (maskedForm x (insidePairs S))‖^2 * ‖mask S (load x)‖^2 ≤
      pairMass x S * (‖dualRow x S‖^2 * ‖mask S (load x)‖^2) := by
  let v := dualRow x S
  by_cases z : v = 0
  · have h : hitPair 0 (maskedForm x (insidePairs S)) = 0 := by
      ext j : 1
      simp [hitPair]
    unfold v at z
    simp [z,h]
  have h := dualJoint x S card
  have b := mul_le_mul_of_nonneg_left (show fourReserve x S v ≤ ‖v‖^2 * ‖mask S (load x)‖^2 from
    sub_le_self _ (sq_nonneg _)) (pairReserve_nonneg x S v)
  have f := h.trans b
  apply le_of_mul_le_mul_left _ (pow_pos (norm_pos_iff.mpr z) 2)
  unfold pairReserve at f
  unfold v at *
  linarith only [f]

theorem pairTight (x : Input) (S : Finset Orb) (card : S.card = 7)
    (pos : 0 < ‖mask S (load x)‖^2)
    (tight : ‖dualRow x S‖^2 = pairMass x S * ‖mask S (load x)‖^2) :
    hitPair (dualRow x S) (maskedForm x (insidePairs S)) = 0 := by
  have f := pairGap x S card
  rw [tight] at f
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  exact le_antisymm (le_of_mul_le_mul_right (by linarith only [f]) pos) (sq_nonneg _)

end Seven
#check Seven.weightedRow_eq
#print axioms Seven.weightedRow_eq
#check Seven.dualApply
#print axioms Seven.dualApply
#check Seven.jointRows
#print axioms Seven.jointRows
#check Seven.dualJoint
#print axioms Seven.dualJoint
#check Seven.pairGap
#print axioms Seven.pairGap
#check Seven.pairTight
#print axioms Seven.pairTight
