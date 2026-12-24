import PairAxis.Contraction
import PairAxis.Erasure
/-! Two parts of the same projection. The missing mass of the
test form is measured at the very axis used to split both inputs. -/
noncomputable section
namespace PairAxis
open Fock16 Holes16 Fields16 Slices16
open DeletionFock16 (axis pair pair_put pair_create pair_bound create_axis)
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 4200000

theorem separate (u : Out) (hu : ‖u‖=1) (v w : Ext) :
    ‖⟪v,w⟫_ℂ‖ ≤ ‖create u v‖*‖create u w‖ + ‖lower u v‖*‖lower u w‖ := by
  have eq : ⟪v,w⟫_ℂ = ⟪create u v,create u w⟫_ℂ + ⟪lower u v,lower u w⟫_ℂ := by
    have d : ⟪lower u v,lower u w⟫_ℂ = ⟪v,create u (lower u w)⟫_ℂ := by
      rw [← inner_conj_symm,← ca,inner_conj_symm]
    rw [d,ca,← inner_add_right,ac,hu,Complex.ofReal_one,one_pow,one_smul]
  rw [eq]
  exact (norm_add_le _ _).trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))

theorem root (z : ℝ) (zl : 0 ≤ z) (zr : z ≤ 1/3) :
    let k := (Real.sqrt z+Real.sqrt (4-3*z))/2
    1 ≤ k ∧ k^2-k*Real.sqrt z=1-z := by
  dsimp only
  have h := Real.sq_sqrt zl
  have t := Real.sq_sqrt (show 0 ≤ 4-3*z by linarith)
  refine ⟨?_,by linarith only [h,t]⟩
  have v := Real.sqrt_nonneg z
  have b := Real.sqrt_nonneg (4-3*z)
  have f : Real.sqrt z ≤ 1 := by nlinarith
  by_contra! e
  linarith only [e,h,t,mul_pos (show 0 < 2-Real.sqrt z-Real.sqrt (4-3*z) by linarith)
    (show 0 < 2-Real.sqrt z+Real.sqrt (4-3*z) by linarith),
    mul_nonneg v (sub_nonneg.mpr f)]

theorem estimate (x y r s k A B : ℝ) (hk : 1 ≤ k) (t : k^2-k*A=B^2) (ha : 0 ≤ A) :
    A*x*y + B*(r*y+s*x) ≤ k/2*((x^2+r^2)+(y^2+s^2)) := by
  apply le_of_mul_le_mul_left _ (show 0 < 2*k by linarith)
  linarith only [sq_nonneg (k*r-B*y), sq_nonneg (k*s-B*x),
    congrArg (fun w : ℝ => w*(x^2+y^2)) t,
    mul_nonneg (mul_nonneg ha (show 0 ≤ k by linarith)) (sq_nonneg (x-y))]

theorem projected_mul (v : Ext) (hv : ‖v‖=1)
    (u : Out) (hu : ‖u‖=1) (z : ℝ) (hz : z=1-‖lower u v‖^2)
    (zl : 0 ≤ z) (zr : z ≤ 1/3) {x y : Ext} (hx : grade 2 x) (hy : grade 2 y) :
    ‖⟪v,mul2 x y⟫_ℂ‖ ≤ ((Real.sqrt z+Real.sqrt (4-3*z))/2)/2*(‖x‖^2+‖y‖^2) := by
  have n (w : Ext) : ‖create u w‖^2+‖lower u w‖^2=‖w‖^2 := by
    simpa only [hu,one_pow,one_mul] using pyth u w
  have l : ‖create u v‖ = Real.sqrt z := by
    rw [← Real.sqrt_sq (norm_nonneg (create u v))]
    congr 1
    have h := n v
    rw [hv] at h
    linarith
  obtain ⟨hk,t⟩ := root z zl zr
  have g : 1-z=‖lower u v‖^2 := by linarith only [hz]
  apply (separate u hu v _).trans
  apply (add_le_add (mul_le_mul_of_nonneg_left (create_norm hx hy u hu) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (lower_norm hx hy u hu) (norm_nonneg _))).trans
  rw [l,← n x,← n y,← mul_assoc (Real.sqrt z)]
  exact estimate _ _ _ _ _ _ _ hk (t.trans g) (Real.sqrt_nonneg z)

#print axioms projected_mul
end PairAxis
