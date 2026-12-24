import BFProj.Compressed

/-! The two pure contributions to the product JF have sum of norms
at most one. Keep these norms separate from the four mixed ones. -/
noncomputable section
namespace BFProj
open Fock16 Holes16 Fields16
open DeletionFock16 (pair pair_bound)
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 5500000

theorem jf_pair (D : Frame) (J : VDrop16.Probe) (F : Inn →ₗ[ℂ] Ext)
    (hj : CF16.mass D J = 1) (hf : CF16.mass D F = 1) :
    let Q := CF16.jf Fock16.C J F
    left D Q + right D Q ≤ 1 ∧ left D Q^2 + right D Q^2 + mid D Q^2 ≤ 3/2 := by
  let Q := CF16.jf Fock16.C J F
  have one (i j : Fin 4) :
      2*‖Q (D i) (D j)‖ ≤ ‖J (D i)‖^2+‖F (D j)‖^2+‖J (D j)‖^2+‖F (D i)‖^2 := by
    have q : ‖Q (D i) (D j)‖ ≤ ‖J (D i)‖ * ‖F (D j)‖ + ‖J (D j)‖ * ‖F (D i)‖ :=
      (norm_sub_le (create (J (D i)) (F (D j))) (create (J (D j)) (F (D i)))).trans
        (add_le_add (Fock16.bound _ _) (Fock16.bound _ _))
    linarith only [q,sq_nonneg (‖J (D i)‖-‖F (D j)‖),sq_nonneg (‖J (D j)‖-‖F (D i)‖)]
  have score := CF16.joint_top Fock16.C Fock16.bound J F D hj hf
  have t : Real.sqrt (CF16.top D J * (1-CF16.top D J)) ≤ 1/2 := by
    exact (Real.sqrt_le_iff).mpr ⟨by norm_num, by linarith only [sq_nonneg (CF16.top D J-1/2)]⟩
  rw [CF16.split D (CF16.jf_skew _ _ _)] at score
  rw [CF16.mass,Fin.sum_univ_four] at hj hf
  refine ⟨?_,?_⟩
  · change ‖Q (D 0) (D 1)‖ + ‖Q (D 2) (D 3)‖ ≤ 1
    linarith only [hj,hf,one 0 1,one 2 3]
  · rw [mid_sq]
    exact score.trans (by linarith only [t])

theorem jf_volume (D : Frame) (Q C : Rows) :
    ‖CF16.volume pair Q C D‖ ≤ left D C * right D Q + right D C * left D Q + mid D C * mid D Q := by
  let a := fun i j => ‖Q (D i) (D j)‖
  let b := fun i j => ‖C (D i) (D j)‖
  have mix : a 0 2*b 1 3+a 1 3*b 0 2+a 0 3*b 1 2+a 1 2*b 0 3 ≤ mid D C * mid D Q := by
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    change _ ≤ (mid D C * mid D Q)^2
    rw [mul_pow,mid_sq,mid_sq]
    change _ ≤ (b 0 2^2+b 0 3^2+b 1 2^2+b 1 3^2)*(a 0 2^2+a 0 3^2+a 1 2^2+a 1 3^2)
    linarith only [sq_nonneg (a 0 2*b 0 2-a 1 3*b 1 3),sq_nonneg (a 0 2*b 1 2-a 0 3*b 1 3),
      sq_nonneg (a 0 2*b 0 3-a 1 2*b 1 3),sq_nonneg (a 1 3*b 1 2-a 0 3*b 0 2),
      sq_nonneg (a 1 3*b 0 3-a 1 2*b 0 2),sq_nonneg (a 0 3*b 0 3-a 1 2*b 1 2)]
  rw [CF16.volume]
  apply (CF16.triangle _ _ _ _ _ _).trans
  unfold a b at mix
  unfold left right
  linarith only [mix,pair_bound (Q (D 0) (D 1)) (C (D 2) (D 3)),
    pair_bound (Q (D 2) (D 3)) (C (D 0) (D 1)),pair_bound (Q (D 0) (D 2)) (C (D 1) (D 3)),
    pair_bound (Q (D 1) (D 3)) (C (D 0) (D 2)),pair_bound (Q (D 0) (D 3)) (C (D 1) (D 2)),
    pair_bound (Q (D 1) (D 2)) (C (D 0) (D 3))]

open DeletionFock16 (mass first)

theorem cf_frame (X : X10) (J : VDrop16.Probe) (hj : CF16.mass basis J = 1) (D : Frame) :
    ∃ Q : Rows, let C := Blocks16.C X
      left D Q + right D Q ≤ 1 ∧ left D Q^2 + right D Q^2 + mid D Q^2 ≤ 3/2 ∧
      VDrop16.z X J ^ 2 ≤ 4 * mass first X 3 *
        (left D C * right D Q + right D C * left D Q + mid D C * mid D Q)^2 := by
  let C := Blocks16.C X
  let F := Blocks16.F X
  obtain ⟨F',hF',hh⟩ := CF16.normalization basis F
  let Q := CF16.jf Fock16.C J F'
  have shape := jf_pair D J F' ((CF16.mass_inv D basis J).trans hj)
    ((CF16.mass_inv D basis F').trans hF')
  have hd : 0 ≤ CF16.mass basis F := by unfold CF16.mass; positivity
  have eq : CF16.volume pair (CF16.jf Fock16.C J F) C basis =
      (↑(Real.sqrt (CF16.mass basis F)):ℂ) * CF16.volume pair Q C basis := by
    conv_lhs => rw [hh]
    exact CF16.volume_scale _ _ _ _ _ _ _
  let a := CF16.volume pair (CF16.jf Fock16.C J F) C basis
  have est : a.re^2 ≤ ‖a‖^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm a) _
  unfold a at est
  rw [eq,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_pow,
    Real.sq_sqrt hd,CF16.volume_inv pair (CF16.jf_skew Fock16.C J F') (Blocks16.C_skew X) basis D] at est
  refine ⟨Q,shape.1,shape.2,?_⟩
  rw [Blocks16.mass_F,VDrop16.z,CFFock16.z]
  change (-2 * (CF16.volume pair (CF16.jf Fock16.C J F) C basis).re)^2 ≤
    4 * CF16.mass basis F * (left D C * right D Q + right D C * left D Q + mid D C * mid D Q)^2
  rw [eq]
  have upper := pow_le_pow_left₀ (norm_nonneg _) (jf_volume D Q C) 2
  linarith only [est,mul_le_mul_of_nonneg_left upper hd]

#print axioms jf_pair
#print axioms jf_volume
#print axioms cf_frame
end BFProj
