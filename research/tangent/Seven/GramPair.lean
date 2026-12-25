import Seven.Gram
noncomputable section
namespace Seven
open Ten FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6500000

theorem maskedSkew (x : Input) (S : Finset Orb) :
    skewArray (maskedForm x (insidePairs S)) := by
  intro i j
  have neg : CPair.coeff (load x) i j = -CPair.coeff (load x) j i :=
    DeletionFock16.pair_neg10 _ _
  by_cases a : i ∈ S <;> by_cases b : j ∈ S <;>
    simp [maskedForm,insidePairs,a,b,neg]

theorem doubleSkew (S : Finset Orb) (X : Space) :
    skewArray (doublePush S X) := by
  intro i j
  change put i (put j X) S = - put j (put i X) S
  rw [Purity16.pc]
  rfl

theorem hitZero (v : V Orb) (S : Finset Orb) (X : Space) :
    hitPair v (doublePush S (create v X)) = 0 := by
  have nil : create v (create v X) = 0 := by
    have d : (2:ℂ) • create v (create v X) = 0 := by
      rw [two_smul,add_eq_zero_iff_eq_neg]
      exact Fock16.skew v v X
    exact (smul_eq_zero.mp d).resolve_left (by norm_num)
  ext j : 1
  have flip : create v (put j (create v X)) = -put j (create v (create v X)) := by
    simpa only [DeletionFock16.create_axis] using Fock16.skew v (DeletionFock16.axis j) (create v X)
  rw [nil,map_zero,neg_zero] at flip
  have z := congrArg (fun w : Space => w S) flip
  simpa only [create,LinearMap.sum_apply,LinearMap.smul_apply,eval_sum,PiLp.smul_apply,
    smul_eq_mul,hitPair,doublePush,PiLp.toLp_apply] using z

def pairReserve (x : Input) (S : Finset Orb) (v : V Orb) :=
  ‖v‖^2 * pairMass x S - ‖hitPair v (maskedForm x (insidePairs S))‖^2

def fourReserve (x : Input) (S : Finset Orb) (v : V Orb) :=
  ‖v‖^2 * ‖mask S (load x)‖^2 - ‖lower v (mask S (load x))‖^2

theorem pairFreeMass (x : Input) (S : Finset Orb) (v : V Orb) :
    ‖pairFree v (maskedForm x (insidePairs S))‖^2 = 2*‖v‖^2*pairReserve x S v := by
  rw [freeNorm v (maskedSkew x S),pairReserve,pairMass]
  ring

theorem pairReserve_nonneg (x : Input) (S : Finset Orb) (v : V Orb) :
    0 ≤ pairReserve x S v := by
  by_cases z : v = 0
  · have h : hitPair 0 (maskedForm x (insidePairs S)) = 0 := by
      ext j : 1
      simp [hitPair]
    simp [pairReserve,z,h]
  have pos := mul_pos (by norm_num : (0:ℝ) < 2) (pow_pos (norm_pos_iff.mpr z) 2)
  apply le_of_mul_le_mul_left _ pos
  rw [mul_zero,← pairFreeMass]
  exact sq_nonneg _

theorem fourReserve_lower (x : Input) (S : Finset Orb) (v : V Orb) :
    ‖mask S (create v (load x))‖^2 ≤ fourReserve x S v :=
  le_sub_iff_add_le.mpr (createRetain S v (load x))

theorem topJoint (x : Input) (S : Finset Orb) (card : S.card = 7) (v : V Orb) :
    ‖v‖^2 * ‖create v (CPair.make (CPair.polar (load x)) (load x)) S‖^2 ≤
      pairReserve x S v * fourReserve x S v := by
  by_cases z : v = 0
  · rw [z,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_mul]
    exact mul_nonneg (pairReserve_nonneg x S 0)
      ((sq_nonneg _).trans (fourReserve_lower x S 0))
  have gr : grade 5 (create v (load x)) := by
    intro A a
    have d (i : Orb) := putStep (load_grade x) i A a
    simp only [create,LinearMap.sum_apply,LinearMap.smul_apply,eval_sum,PiLp.smul_apply,d,
      smul_zero,Finset.sum_const_zero]
  have b := pow_le_pow_left₀ (norm_nonneg _)
    (norm_inner_le_norm (𝕜:=ℂ) (pairFree v (maskedForm x (insidePairs S)))
      (doublePush S (create v (load x)))) 2
  rw [freeDot _ _ (doubleSkew S _) (hitZero v S (load x)),topInner,← createPair,
    norm_mul,norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,
    mul_pow,mul_pow,mul_pow,sq_abs,pairFreeMass,doubleNorm S card _ gr] at b
  apply le_trans _ (mul_le_mul_of_nonneg_left (fourReserve_lower x S v) (pairReserve_nonneg x S v))
  apply le_of_mul_le_mul_left _ (pow_pos (norm_pos_iff.mpr z) 2)
  linarith only [b]

end Seven
#check Seven.maskedSkew
#print axioms Seven.maskedSkew
#check Seven.doubleSkew
#print axioms Seven.doubleSkew
#check Seven.hitZero
#print axioms Seven.hitZero
#check Seven.pairFreeMass
#print axioms Seven.pairFreeMass
#check Seven.pairReserve_nonneg
#print axioms Seven.pairReserve_nonneg
#check Seven.fourReserve_lower
#print axioms Seven.fourReserve_lower
#check Seven.topJoint
#print axioms Seven.topJoint
