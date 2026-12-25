import PairAxis.Projection
/-! The two-component estimate works on the entire probability interval.
This permits testing a highly occupied dual axis as well as a least one. -/
noncomputable section
namespace Attack90.Broad
open PairAxis
open Fock16 Holes16 Fields16 Slices16
open DeletionFock16 (axis pair pair_put pair_create pair_bound create_axis)
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 4200000

open DeletionFock16 (block row_block phase phase_norm coeff last)
open Factor16 (factor row_put_out)
open TopMap16 (L top)

theorem root (z : ℝ) (zl : 0 ≤ z) (zr : z ≤ 1) :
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

theorem support2 (x y r s k A B : ℝ) (hk : 1 ≤ k) (t : k^2-k*A=B^2) (ha : 0 ≤ A) :
    A*x*y + B*(r*y+s*x) ≤ k/2*((x^2+r^2)+(y^2+s^2)) := by
  apply le_of_mul_le_mul_left _ (show 0 < 2*k by linarith)
  linarith only [sq_nonneg (k*r-B*y), sq_nonneg (k*s-B*x),
    congrArg (fun w : ℝ => w*(x^2+y^2)) t,
    mul_nonneg (mul_nonneg ha (show 0 ≤ k by linarith)) (sq_nonneg (x-y))]

theorem projected_mul (v : Ext) (hv : ‖v‖=1)
    (u : Out) (hu : ‖u‖=1) (z : ℝ) (hz : z=1-‖lower u v‖^2)
    (zl : 0 ≤ z) (zr : z ≤ 1) {x y : Ext} (hx : grade 2 x) (hy : grade 2 y) :
    ‖⟪v,mul2 x y⟫_ℂ‖ ≤ ((Real.sqrt z+Real.sqrt (4-3*z))/2)/2*(‖x‖^2+‖y‖^2) := by
  have n (w : Ext) : ‖create u w‖^2+‖lower u w‖^2=‖w‖^2 := by
    simpa only [hu,one_pow,one_mul] using pyth u w
  have l : ‖create u v‖ = Real.sqrt z := by
    rw [← Real.sqrt_sq (norm_nonneg (create u v))]
    congr 1
    have h := n v
    rw [hv] at h
    linarith
  obtain ⟨hk,t⟩ := Attack90.Broad.root z zl zr
  have g : 1-z=‖lower u v‖^2 := by linarith only [hz]
  apply (separate u hu v _).trans
  apply (add_le_add (mul_le_mul_of_nonneg_left (create_norm hx hy u hu) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (lower_norm hx hy u hu) (norm_nonneg _))).trans
  rw [l,← n x,← n y,← mul_assoc (Real.sqrt z)]
  exact support2 _ _ _ _ _ _ _ hk (t.trans g) (Real.sqrt_nonneg z)

theorem projected_cc (X : X10) (hx : grade 4 X) (v : Ext) (hv : ‖v‖=1)
    (u : Out) (hu : ‖u‖=1) (z : ℝ) (hz : z=1-‖lower u v‖^2)
    (zl : 0 ≤ z) (zr : z ≤ 1) :
    ‖⟪v,cc X⟫_ℂ‖ ≤ ((Real.sqrt z+Real.sqrt (4-3*z))/2)*Geom16.blocks X 2 := by
  rw [cc,inner_sum]
  apply (norm_sum_le _ _).trans
  refine (Finset.sum_le_sum (s:=Finset.univ)
    (g:=fun s : Face4 => ((Real.sqrt z+Real.sqrt (4-3*z))/2)/2*
      (‖row (block X 2) s‖^2+‖row (block X 2) sᶜ‖^2)) (fun s _ => ?_)).trans ?_
  · rw [inner_smul_right,norm_mul,norm_neg,phase_norm,one_mul]
    exact Attack90.Broad.projected_mul v hv u hu z hz zl zr (row2 hx s) (row2 hx sᶜ)
  · let e : Face4 ≃ Face4 := ⟨fun s => sᶜ,fun s => sᶜ,compl_compl,compl_compl⟩
    have comp : ∑ s : Face4, ‖row (block X 2) sᶜ‖^2 = Geom16.blocks X 2 :=
      (Equiv.sum_comp e (fun s => ‖row (block X 2) s‖^2)).trans (row_sum X)
    rw [← Finset.mul_sum,Finset.sum_add_distrib,comp,row_sum]
    exact le_of_eq (by ring)

theorem projection (X : X10) (hx : grade 4 X) (v : Ext) (hv : ‖v‖=1)
    (_gv : grade 4 v)
    (pr : ∀ Y, ‖⟪top X,L Y⟫_ℂ‖ ≤ ‖top X‖ * ‖⟪v,Y⟫_ℂ‖)
    (u : Out) (hu : ‖u‖=1) (z : ℝ) (hz : z=1-‖lower u v‖^2)
    (zl : 0 ≤ z) (zr : z ≤ 1) :
    Geom16.K X ≤ ((Real.sqrt z+Real.sqrt (4-3*z))/2)*Geom16.blocks X 2 := by
  apply le_trans _ (Attack90.Broad.projected_cc X hx v hv u hu z hz zl zr)
  rw [Geom16.K,BF16.projected,TopMap16.K,identify hx]
  rcases (norm_nonneg (top X)).eq_or_lt with z0|p
  · rw [← z0,div_zero];exact norm_nonneg _
  · rw [div_le_iff₀ p,mul_comm]
    exact pr _


end Attack90.Broad
#print axioms Attack90.Broad.root
#print axioms Attack90.Broad.projected_mul
#print axioms Attack90.Broad.projected_cc
#print axioms Attack90.Broad.projection
