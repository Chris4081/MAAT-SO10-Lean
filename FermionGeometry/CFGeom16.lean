import FermionGeometry.CFBounds16
import FermionGeometry.CFPair16
noncomputable section
namespace CF16
open Module
set_option maxHeartbeats 6500000
variable {U E G H K : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℂ U]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

theorem triangle (a b c d e f : ℂ) :
    ‖a+b-c-d+e+f‖ ≤ ‖a‖+‖b‖+‖c‖+‖d‖+‖e‖+‖f‖ := by
  linarith only [norm_add_le a b,norm_sub_le (a+b) c,norm_sub_le (a+b-c) d,
    norm_add_le (a+b-c-d) e,norm_add_le (a+b-c-d+e) f]

theorem bound_vol (B : Basis4 U) (T : H →ₗ[ℂ] K →ₗ[ℂ] ℂ)
    (Q : U →ₗ[ℂ] U →ₗ[ℂ] H) (C : U →ₗ[ℂ] U →ₗ[ℂ] K)
    (hT : ∀ a b, ‖T a b‖ ≤ ‖a‖*‖b‖) :
    ‖volume T Q C B‖ ≤ Real.sqrt (pp B Q)*Real.sqrt (pp B C) +
      Real.sqrt (mm B Q)*Real.sqrt (mm B C) := by
  let a := fun i j => ‖Q (B i) (B j)‖
  let b := fun i j => ‖C (B i) (B j)‖
  have hp : a 0 1*b 2 3+a 2 3*b 0 1 ≤ Real.sqrt (pp B Q)*Real.sqrt (pp B C) := by
    rw [← Real.sqrt_mul (by unfold pp; positivity)]
    apply Real.le_sqrt_of_sq_le
    unfold pp a b
    linarith only [sq_nonneg (‖Q (B 0) (B 1)‖*‖C (B 0) (B 1)‖-‖Q (B 2) (B 3)‖*‖C (B 2) (B 3)‖)]
  have hm : a 0 2*b 1 3+a 1 3*b 0 2+a 0 3*b 1 2+a 1 2*b 0 3 ≤
      Real.sqrt (mm B Q)*Real.sqrt (mm B C) := by
    rw [← Real.sqrt_mul (by unfold mm; positivity)]
    apply Real.le_sqrt_of_sq_le
    change _ ≤ (a 0 2^2+a 0 3^2+a 1 2^2+a 1 3^2)*(b 0 2^2+b 0 3^2+b 1 2^2+b 1 3^2)
    linarith only [sq_nonneg (a 0 2*b 0 2-a 1 3*b 1 3),sq_nonneg (a 0 2*b 1 2-a 0 3*b 1 3),
      sq_nonneg (a 0 2*b 0 3-a 1 2*b 1 3),sq_nonneg (a 1 3*b 1 2-a 0 3*b 0 2),
      sq_nonneg (a 1 3*b 0 3-a 1 2*b 0 2),sq_nonneg (a 0 3*b 0 3-a 1 2*b 1 2)]
  unfold volume
  refine (triangle _ _ _ _ _ _).trans ?_
  unfold a b at hp hm
  linarith only [hp,hm,hT (Q (B 0) (B 1)) (C (B 2) (B 3)),hT (Q (B 2) (B 3)) (C (B 0) (B 1)),
    hT (Q (B 0) (B 2)) (C (B 1) (B 3)),hT (Q (B 1) (B 3)) (C (B 0) (B 2)),
    hT (Q (B 0) (B 3)) (C (B 1) (B 2)),hT (Q (B 1) (B 2)) (C (B 0) (B 3))]

variable [FiniteDimensional ℂ U] [FiniteDimensional ℂ K]
    [FiniteDimensional ℂ G] [FiniteDimensional ℂ E] [FiniteDimensional ℂ H]

theorem mixed {d e z η : ℝ} (B : Basis4 U) (W : G →ₗ[ℂ] E →ₗ[ℂ] H)
    (J : U →ₗ[ℂ] G) (F : U →ₗ[ℂ] E) (R : K →ₗ[ℂ] ℂ)
    (C : U →ₗ[ℂ] U →ₗ[ℂ] K) (T : H →ₗ[ℂ] K →ₗ[ℂ] ℂ)
    (hJ : mass B J = 1) (hF : mass B F = 1) (hC : skew C)
    (hw : ∀ a b, ‖W a b‖ ≤ ‖a‖*‖b‖)
    (hR : ∀ a, ‖R a‖ ≤ Real.sqrt e * ‖a‖)
    (hT : ∀ a b, ‖T a b‖ ≤ ‖a‖*‖b‖)
    (hd : 0 ≤ d) (he : 0 ≤ e)
    (hη : η^2=sq B (ce R C))
    (hz : z^2 ≤ 4*d*‖volume T (jf W J F) C B‖^2) :
    Mixed (sq B C) d e (top B J) z η := by
  obtain ⟨D,s₀₂,s₀₃,s₁₂,s₁₃⟩ := VPositive16.frame (by simpa using Module.finrank_eq_card_basis B.toBasis)
    (ce R C) (ce_skew R hC)
  let Q := jf W J F
  have hQ : skew Q := jf_skew W J F
  have sf : mm D (ce R C) = 0 := by simp [mm,s₀₂,s₀₃,s₁₂,s₁₃]
  have lt1 : 0 ≤ top B J := by unfold top;positivity
  have lt2 : 0 ≤ 1 - top B J := by
    unfold mass at hJ
    rw [Fin.sum_univ_four] at hJ
    unfold top
    linarith only [hJ,sq_nonneg ‖J (B 2)‖,sq_nonneg ‖J (B 3)‖]
  refine ⟨Real.sqrt (top B J*(1-top B J)),Real.sqrt (pp D Q),Real.sqrt (mm D Q),
    Real.sqrt (pp D C), Real.sqrt (mm D C),Real.sq_sqrt (mul_nonneg lt1 lt2),?_,?_,?_,?_,?_⟩
  · rw [Real.sq_sqrt (by unfold pp;positivity), Real.sq_sqrt (by unfold mm;positivity),
      ← split D hQ, sq_inv D B]
    exact joint_top W hw J F B hJ hF
  · rw [Real.sq_sqrt (by unfold pp;positivity),Real.sq_sqrt (by unfold mm;positivity)]
    exact joint_pure W hw J F D ((mass_inv D B J).trans hJ) ((mass_inv D B F).trans hF)
  · rw [Real.sq_sqrt (by unfold pp;positivity),Real.sq_sqrt (by unfold mm;positivity),
      ← split D hC, sq_inv D B]
  · rw [Real.sq_sqrt (by unfold pp;positivity), hη, sq_inv B D, split D (ce_skew R hC),sf,add_zero]
    have bound (x : K) : ‖R x‖^2 ≤ e * ‖x‖^2 := by
      have u := pow_le_pow_left₀ (norm_nonneg _) (hR x) 2
      rwa [mul_pow,Real.sq_sqrt he] at u
    unfold pp
    rw [mul_add]
    exact add_le_add (bound _) (bound _)
  · rw [volume_inv T (jf_skew W J F) hC B D] at hz
    exact hz.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (bound_vol D T Q C hT) _) (by positivity))

end CF16
