import Upper96.Derivative
import Mathlib.Analysis.Calculus.LagrangeMultipliers

noncomputable section
namespace MAAT.Fock.Cap
open MAAT.Fermion
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

lemma strictS (X : Four) : HasStrictFDerivAt S (fderiv ℝ S X) X := by
  have cont : ContDiff ℝ 2 S := by
    have e : S = fun x => 4*(N x)^2 - D x := by funext x; simp [S,D]
    rw [e]
    exact (contDiff_const.mul ((smoothN 2).pow 2)).sub (poly_smooth degreeD)
  exact cont.hasStrictFDerivAt (by norm_num)

lemma strictW (X : Four) : HasStrictFDerivAt wedgeSq (fderiv ℝ wedgeSq X) X := by
  have cont : ContDiff ℝ 2 wedgeSq := by
    have e : wedgeSq = fun x => 2*D x-P x := by funext x; linarith only [exterior_identity x]
    rw [e]
    exact (contDiff_const.mul (poly_smooth degreeD)).sub (smoothP 2)
  exact cont.hasStrictFDerivAt (by norm_num)

lemma strictN (X : Four) : HasStrictFDerivAt N (fderiv ℝ N X) X :=
  (smoothN 2).hasStrictFDerivAt (by norm_num)

lemma along {f : Four → ℝ} {a : ℝ} {X Y : Four}
    (d : HasStrictFDerivAt f (fderiv ℝ f X) X)
    (e : HasDerivAt (fun r : ℝ => f (X+r • Y)) a 0) : fderiv ℝ f X Y = a := by
  have h : HasDerivAt (fun r : ℝ => X+r • Y) Y 0 := by
    simpa only [one_smul,zero_add] using (hasDerivAt_const (0:ℝ) X).add ((hasDerivAt_id' (0:ℝ)).smul_const Y)
  exact (d.hasFDerivAt.comp_hasDerivAt_of_eq 0 h (by simp)).unique e

lemma stationary {X : Four} {t : Axis → ℝ} (hd : TM X=Matrix.diagonal t)
    (n : N X=1) (s : S X=56/27) (hw : 0 < wedgeSq X)
    (max : ∀ Y : Four, N Y=1 → S Y=56/27 → wedgeSq Y ≤ wedgeSq X) :
    ∃ μ ν : ℝ, (∀ Y, fderiv ℝ wedgeSq X Y + μ*fderiv ℝ S X Y + ν*fderiv ℝ N X Y = 0) ∧
      0 < μ ∧ 2/27*wedgeSq X ≤ μ*V X ∧ μ*V X=S X*wedgeSq X-J X/2 := by
  let f : Bool → Four → ℝ := fun i => if i then S else N
  have reg : ∀ i, HasStrictFDerivAt (f i) (fderiv ℝ (f i) X) X := by
    intro i; cases i
    · exact strictN X
    · exact strictS X
  have he : IsLocalExtrOn wedgeSq {Y | ∀ i, f i Y=f i X} X := by
    right
    filter_upwards [self_mem_nhdsWithin] with Y h
    exact max Y ((h false).trans n) ((h true).trans s)
  obtain ⟨c,k,nz,rel⟩ := he.exists_multipliers_of_hasStrictFDerivAt reg (strictW X)
  have eq (Y : Four) : c true * fderiv ℝ S X Y + c false * fderiv ℝ N X Y +
      k * fderiv ℝ wedgeSq X Y = 0 := by
    have r := congrArg (fun h => h Y) rel
    simpa [Fintype.sum_bool,f] using r
  have v := nonsingular X n s hw
  obtain ⟨an,asq,aw⟩ := derivs hd n
  have e := eq (center X)
  rw [along (strictN X) an,along (strictS X) asq,along (strictW X) aw] at e
  have kn : k ≠ 0 := by
    intro k0
    rw [k0,zero_mul,mul_zero,add_zero,add_zero] at e
    have a := (mul_eq_zero.mp e).resolve_right (by positivity)
    have b := eq X
    rw [along (strictN X) (dnorm X X),← en,amp_norm,n,a,k0,zero_mul,zero_mul,zero_add,add_zero] at b
    have c0 : c = 0 := by
      funext i; cases i
      · change c false=0; linarith only [b]
      · exact a
    exact nz (by rw [c0,k0];rfl)
  let μ := c true/k
  have m : J X-2*S X*wedgeSq X+2*μ*V X=0 := by
    unfold μ
    field_simp
    linarith only [e]
  obtain ⟨pos,low⟩ := Upper96.multiplier _ _ _ _ _ s hw v (capJ X n) m
  refine ⟨μ,c false/k,?_,pos,low,by linarith only [m]⟩
  intro Y
  unfold μ
  field_simp
  linarith only [eq Y]

end MAAT.Fock.Cap
