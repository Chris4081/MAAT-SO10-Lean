import Dual89.Envelope
import Attack90.Boxes
noncomputable section
namespace Dual89
open BFProj FourCut Purity16 Fock16
set_option maxHeartbeats 4800000

open Attack90 Proj91

lemma sharpen {m v L : ℝ} (d : Data m v L) (m0 : 0 ≤ m)
    (v0 : 0 ≤ v) (vb : v ≤ 0.085) (lo : 2.625 ≤ L) (hi : L ≤ 8/3) :
    m^2+0.534*v^2 ≤ (6-L)^2/12 := by
  have rr := Real.sq_sqrt (show (0:ℝ) ≤ 12 by norm_num)
  have vs := pow_le_pow_left₀ v0 vb 2
  have w := curve (Real.sqrt_pos.mpr (by norm_num)) rr d (show 0 ≤ 1.8*v by positivity)
    (by linarith only [vs])
  have k : Real.sqrt 12*m ≤ 6-L-0.964*v^2 := by
    linarith only [w,mul_le_mul_of_nonneg_right lo (sq_nonneg v),sq_nonneg v]
  have f := pow_le_pow_left₀ (by positivity) k 2
  rw [mul_pow,rr] at f
  linarith only [f,mul_le_mul_of_nonneg_right hi (sq_nonneg v),
    mul_le_mul_of_nonneg_left vs (sq_nonneg v),sq_nonneg v]

lemma bar {m v L u D l t a b : ℝ} (h : 32/27 ≤ m^2+v^2/2+(4-L)^2/8)
    (m0 : 0 ≤ m) (lo : u ≤ L) (hi : L ≤ 4)
    (line : m+t*v ≤ D-l*L) (va : a ≤ v) (vb : v ≤ b) (lp : 0 ≤ l)
    (ab : a < b) (p : (D-l*u-t*a)^2+a^2/2+(4-u)^2/8 < 32/27)
    (q : (D-l*u-t*b)^2+b^2/2+(4-u)^2/8 < 32/27) : False := by
  have pm : m ≤ D-l*u-t*v := by linarith only [line,mul_le_mul_of_nonneg_left lo lp]
  have mac := pow_le_pow_left₀ m0 pm 2
  have ey := pow_le_pow_left₀ (sub_nonneg.mpr hi) (sub_le_sub_left lo 4) 2
  have u1 : (D-l*u-t*v)^2+v^2/2+(4-u)^2/8 < 32/27 := by
    apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr ab.le)
    have den := mul_nonneg (sub_nonneg.mpr va) (sub_nonneg.mpr vb)
    have r := mul_nonneg (mul_nonneg (sub_nonneg.mpr ab.le)
      (show 0 ≤ t^2+1/2 by positivity)) den
    rcases vb.eq_or_lt with f|f
    · rw [f];exact mul_lt_mul_of_pos_left q (sub_pos.mpr ab)
    linarith only [mul_lt_mul_of_pos_left p (sub_pos.mpr f),
      mul_le_mul_of_nonneg_left q.le (sub_nonneg.mpr va),r]
  linarith only [h,mac,ey,u1]

def tailCuts (L S : ℝ) : Prop :=
  (2.624 ≤ L → 0.259 < S) ∧ (2.625 ≤ L → 0.3 < S) ∧
  (2.62535 ≤ L → 0.325 < S) ∧ (2.62539 ≤ L → 0.337 < S)

theorem tailCuts_of (x : Space) (hx : grade 4 x) (unit : ‖x‖^2 = 1)
    (hi : occupation x ≤ 8/3) (hit : 32/27 ≤ CPair.wt (CPair.coeff x)) :
    tailCuts (occupation x) (tail x) := by
  obtain ⟨hl,_,_,w,q,_⟩ := four x hx unit
  have h : 32/27 ≤ M x^2+(Vout x)^2/2+(4-occupation x)^2/8 := by linarith only [w,q,hit]
  have d := coupled x hx unit
  have m0 : 0 ≤ M x := norm_nonneg _
  have v0 : 0 ≤ Vout x := Real.sqrt_nonneg _
  have small (lo : 2.624 ≤ occupation x) : Vout x ≤ 0.13 := by
    by_contra! a
    have vb : Vout x ≤ 0.69 := by
      apply le_of_sq_le_sq _ (by norm_num)
      linarith only [q,sq_nonneg (Yout x),
        pow_le_pow_left₀ (sub_nonneg.mpr hl) (sub_le_sub_left lo 4) 2]
    rcases le_or_gt (Vout x) 0.21 with c|c
    · apply bar h m0 lo hl (line2 _ _ _ d) a.le c <;> norm_num
    rcases le_or_gt (Vout x) 0.4 with f|f
    · apply bar h m0 lo hl (line3 _ _ _ d) c.le f <;> norm_num
    apply bar h m0 lo hl (line4 _ _ _ d) f.le vb <;> norm_num
  have tiny (lo : 2.625 ≤ occupation x) : Vout x ≤ 0.075 := by
    by_contra! a
    have vb := small (by linarith only [lo])
    rcases le_or_gt (Vout x) 0.115 with c|c
    · apply bar h m0 lo hl (line1 _ _ _ d) a.le c <;> norm_num
    apply bar h m0 lo hl (line2 _ _ _ d) c.le vb <;> norm_num
  have last (lo : 2.625 ≤ occupation x) :
      32/27 + 0.034*Vout x^2 ≤ Dual89.cap (occupation x) := by
    have s := sharpen d m0 v0 (by linarith only [tiny lo]) lo hi
    unfold Dual89.cap
    linarith only [s,h]
  refine ⟨?_,?_,?_,?_⟩ <;> intro lo <;> by_contra! bot <;> apply (not_lt.mpr hit)
  · exact box x hx unit 2.624 0.259 0.13 0.5268 0.72581 1.55551 1.6893857 0.2743636
      (by norm_num [valid,Proj91.top,Proj91.tangent]) lo bot (small lo)
  · exact box x hx unit 2.625 0.3 0.075 0.43969 0.66309 1.63735 1.7185659 0.2841713
      (by norm_num [valid,Proj91.top,Proj91.tangent]) lo bot (tiny lo)
  · have s := (last (by linarith only [lo])).trans (Dual89.mono lo hl)
    unfold Dual89.cap at s
    exact box x hx unit 2.62535 0.325 0.04 0.38757 0.62255 1.68443 1.7284117 0.2874614
      (by norm_num [valid,Proj91.top,Proj91.tangent]) lo bot
      (le_of_sq_le_sq (by linarith only [s]) (by norm_num))
  · have s := (last (by linarith only [lo])).trans (Dual89.mono lo hl)
    unfold Dual89.cap at s
    exact box x hx unit 2.62539 0.337 0.022 0.36278 0.60231 1.70636 1.7309561 0.2883101
      (by norm_num [valid,Proj91.top,Proj91.tangent]) lo bot
      (le_of_sq_le_sq (by linarith only [s]) (by norm_num))

end Dual89
#print axioms Dual89.sharpen
#print axioms Dual89.bar
#print axioms Dual89.tailCuts_of
