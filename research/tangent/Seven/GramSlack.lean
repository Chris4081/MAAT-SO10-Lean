import Seven.GramRows
noncomputable section
namespace Seven
open Ten FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6500000

theorem supportedCreate (v : V Orb) (S : Finset Orb) (X : Space)
    (support : ∀ i, i ∉ S → v i = 0) : mask S (create v X) = create v (mask S X) := by
  have step (i : Orb) : v i • mask S (put i X) = v i • put i (mask S X) := by
    by_cases h : i ∈ S
    · rw [mask_put,if_pos h]
    rw [support i h,zero_smul,zero_smul]
  have commute : mask S (create v X) = ∑ i, v i • mask S (put i X) := by
    ext B : 1
    by_cases b : B ⊆ S <;> simp [Ten.mask,create,eval_sum,b]
  rw [commute]
  simp only [step,create,LinearMap.sum_apply,LinearMap.smul_apply]

theorem supportedNorm (x : Input) (S : Finset Orb) (card : S.card = 7) (v : V Orb)
    (support : ∀ i, i ∉ S → v i = 0) :
    ‖doublePush S (create v (load x))‖^2 = 2*fourReserve x S v := by
  have gr : grade 5 (create v (load x)) := by
    intro A a
    have d (i : Orb) := putStep (load_grade x) i A a
    simp only [create,LinearMap.sum_apply,LinearMap.smul_apply,eval_sum,PiLp.smul_apply,d,
      smul_zero,Finset.sum_const_zero]
  rw [doubleNorm S card _ gr,supportedCreate v S (load x) support,
    fourReserve,← pyth,add_sub_cancel_right]

def alignment (x : Input) (S : Finset Orb) (v : V Orb) : PairSpace :=
  (fourReserve x S v : ℂ) • pairFree v (maskedForm x (insidePairs S)) -
    (((‖v‖^2 : ℝ):ℂ) * conj ⟪dualRow x S,v⟫_ℂ) • doublePush S (create v (load x))

def extraSlack (x : Input) (S : Finset Orb) (v : V Orb) : ℝ :=
  pairReserve x S v * fourReserve x S v - ‖v‖^2 * ‖⟪dualRow x S,v⟫_ℂ‖^2

theorem alignmentNorm (x : Input) (S : Finset Orb) (card : S.card = 7) (v : V Orb)
    (support : ∀ i, i ∉ S → v i = 0) :
    ‖alignment x S v‖^2 = 2*‖v‖^2*fourReserve x S v * extraSlack x S v := by
  rw [alignment,norm_sub_sq (𝕜:=ℂ),inner_smul_left,inner_smul_right,
    freeDot _ _ (doubleSkew S _) (hitZero v S (load x)),topInner,← createPair,← dualApply]
  have precise (a b : ℝ) (z : ℂ) :
      conj (a:ℂ)*((b*conj z) * (b*(2*z))) = ((2*a*b^2*‖z‖^2 : ℝ):ℂ) := by
    rw [Complex.conj_ofReal,Complex.ofReal_mul,Complex.sq_norm,←Complex.mul_conj]
    push_cast
    ring
  rw [precise,show ∀ z : ℝ, RCLike.re (z:ℂ) = z from fun _ => rfl,norm_smul,norm_smul,
    norm_mul,mul_pow,mul_pow,mul_pow,pairFreeMass,supportedNorm x S card v support,
    Complex.norm_real,Real.norm_eq_abs,sq_abs,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Complex.norm_conj,extraSlack]
  ring

theorem dualSupport (x : Input) (S : Finset Orb) (i : Orb) (hi : i ∉ S) :
    dualRow x S i = 0 := by
  simp [dualRow,put_at,hi]

theorem alignmentDual (x : Input) (S : Finset Orb) (card : S.card = 7) :
    ‖alignment x S (dualRow x S)‖^2 =
      2*‖dualRow x S‖^2 * fourReserve x S (dualRow x S) *
      (pairReserve x S (dualRow x S) * fourReserve x S (dualRow x S) - (‖dualRow x S‖^2)^3) := by
  rw [alignmentNorm x S card _ (dualSupport x S),extraSlack,
    inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)]
  ring

end Seven
#check Seven.supportedCreate
#print axioms Seven.supportedCreate
#check Seven.supportedNorm
#print axioms Seven.supportedNorm
#check Seven.alignmentNorm
#print axioms Seven.alignmentNorm
#check Seven.dualSupport
#print axioms Seven.dualSupport
#check Seven.alignmentDual
#print axioms Seven.alignmentDual
