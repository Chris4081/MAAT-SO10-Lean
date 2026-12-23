import Mathlib
/-! An additional estimate retaining the larger singular pair at the source. -/
namespace PCT.Profil
open Set
noncomputable def H (a t : ℝ) := 4*(a^2*(1-a)+(1/a-4)*t)

lemma H_mono {t : ℝ} (ht : t ≤ 1/100) :
    MonotoneOn (fun a => H a t) (Icc (2/5) (16/25)) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
  · unfold H
    fun_prop (disch := (intro x hx; linarith [hx.1]))
  · rw [interior_Icc]
    unfold H
    fun_prop (disch := (intro x hx; linarith [hx.1]))
  rw [interior_Icc]
  intro a ha
  have hp : 0 < a := by linarith [ha.1]
  have hder : HasDerivAt (fun x => H x t) (4*(a^3*(2-3*a)-t)/a^2) a := by
    unfold H
    convert (((((hasDerivAt_id' a).fun_pow 2).mul ((hasDerivAt_id' a).const_sub 1)).add
      ((((hasDerivAt_const a (1:ℝ)).div (hasDerivAt_id' a) hp.ne').sub_const 4).mul_const t)).const_mul 4) using 1
    norm_num
    field_simp
    ring
  rw [hder.deriv]
  have hb : 1/100 ≤ a^3*(2-3*a) := by
    by_cases h : a ≤ 11/20
    · have h1 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2/5) ha.1.le 3
      nlinarith only [mul_le_mul h1 (show 7/20 ≤ 2-3*a by linarith) (by norm_num)
        (by positivity)]
    · have h1 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 11/20) (le_of_not_ge h) 3
      nlinarith only [mul_le_mul h1 (show 2/25 ≤ 2-3*a by linarith [ha.2]) (by norm_num)
        (by positivity)]
  exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (ht.trans hb))) (sq_nonneg _)

theorem initial_speed {a b w A t T R : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (hw : a ≤ w)
    (hA : a ≤ A) (hl : 2/5 ≤ A) (hh : A ≤ 16/25)
    (het : t=(a*b)^2) (ht : t ≤ T) (hp : 0 < T) (hu : T ≤ 1/100)
    (hr : 0 ≤ R) (hsmall : 48/125 ≤ R*(16/27-10*T))
    (h0 : H A 0 ≤ R*(16/27)) (hT : H A T ≤ R*(16/27-10*T)) :
    4*(b^2*w+a^2*(1-w)-4*t) ≤ R*(16/27-10*t) := by
  have ha := hb.trans hba
  have ht0 : 0 ≤ t := het.symm ▸ sq_nonneg _
  have aux : b^2*w+a^2*(1-w) ≤ a^2*(1-a)+a*b^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hw) (show 0 ≤ a^2-b^2 by nlinarith)]
  by_cases hc : a < 2/5
  · have hs : 48/125 ≤ R*(16/27-10*t) := hsmall.trans
      (mul_le_mul_of_nonneg_left (by linarith) hr)
    apply le_trans _ hs
    by_cases he : a ≤ 1/4
    · nlinarith only [aux,ht0,mul_nonneg ha (show 0 ≤ a^2-b^2 by nlinarith),
        show a^2 ≤ 1/16 by nlinarith]
    · have h1 : a^2*(1-a) ≤ 12/125 := by
        nlinarith only [mul_nonneg (show 0 ≤ 2/5-a by linarith)
          (show 0 ≤ 6/25+3/5*a-a^2 by nlinarith)]
      nlinarith only [aux,h1,het,mul_nonneg (show 0 ≤ 4*a^2-a by nlinarith) (sq_nonneg b)]
  have he : a*b^2=(1/a)*t := by
    have ha' : 0 < a := by linarith
    rw [het]; field_simp
  have Hle : 4*(b^2*w+a^2*(1-w)-4*t) ≤ H a t := by unfold H; linarith only [aux,he]
  apply (Hle.trans (H_mono (ht.trans hu) ⟨le_of_not_gt hc,hA.trans hh⟩ ⟨hl,hh⟩ hA)).trans
  apply (mul_le_mul_iff_right₀ hp).mp
  unfold H at *
  nlinarith only [mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr ht),
    mul_le_mul_of_nonneg_left hT ht0]
end PCT.Profil
