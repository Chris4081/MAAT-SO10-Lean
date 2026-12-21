import Gain
import Mathlib.Tactic.Positivity
noncomputable section
namespace Variation.Station
set_option maxHeartbeats 1600000

lemma lower_end (W m a j l r u v : ℝ)
    (hw : 31/27 ≤ W) (hm : 0 ≤ m) (hj : j ≤ 2/5)
    (hsp : 56/27 ≤ 4*(a+j)-10*a*j)
    (hk : (2*a-1)*W ≤ 2*m*a*l)
    (hl : l ≤ 16/27) (mc : m ≤ r) (uc : 1/2 ≤ u)
    (cap : 2*r*(16/27) < (2*31/27:ℝ))
    (top : 2*r*u*(16/27) ≤ (2*u-1)*31/27)
    (tail : 4*(u+v)-10*u*v ≤ 56/27) : j ≤ v := by
  have ha : a ≤ u := by
    by_contra! h
    have ap : 0 ≤ a := by linarith
    have step := mul_le_mul_of_nonneg_left hl (show 0 ≤ 2*m*a by positivity)
    have step' := mul_le_mul_of_nonneg_right mc (show 0 ≤ 2*a*(16/27) by positivity)
    linarith only [step,step',hk,top,mul_le_mul_of_nonneg_left hw
      (show 0 ≤ 2*a-1 by linarith),mul_pos (sub_pos.mpr h) (sub_pos.mpr cap)]
  by_contra! h
  linarith only [hsp,tail,mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ 4-10*j by linarith),
    mul_pos (sub_pos.mpr h) (show 0 < 10*u-4 by linarith)]

lemma reject (m j C r v : ℝ)
    (hj : 0 ≤ j) (mc : r ≤ m) (mm : m ≤ 1/2) (u : j ≤ v)
    (cb : C ≤ (16/27)*j)
    (low : (10-20*j)/27-2*j^2 ≤ (2-4*m)*C)
    (num : (2-4*r)*(16/27)*v < (10-20*v)/27-2*v^2) : False := by
  linarith only [low,num,u,
    mul_le_mul_of_nonneg_left cb (show 0 ≤ 2-4*m by linarith),
    mul_le_mul_of_nonneg_right mc hj,
    mul_le_mul_of_nonneg_left u (show 0 ≤ 2-4*r by linarith),
    mul_nonneg (sub_nonneg.mpr u) (show 0 ≤ v+j by linarith)]

-- a and j are the extreme occupations, l = L-S, C = c_j-S*j,
-- P is the squared norm of the last row of the joint occupation matrix.
theorem three_fifths (W m a j l C P : ℝ)
    (hw : 31/27 ≤ W) (hm : 0 ≤ m) (aj : j ≤ a) (hj : 0 ≤ j) (ja : j ≤ 2/5)
    (hsp : 56/27 ≤ 4*(a+j)-10*a*j)
    (hk : (2*a-1)*W ≤ 2*m*a*l)
    (hl : l ≤ 16/27) (hl' : l ≤ 52/27-6*j)
    (cb : C ≤ (16/27)*j)
    (del : 2*((1-2*j)*W+2*m*C) ≤ 52/27-8*j+2*(C+56/27*j)+4*j^2-P)
    (p0 : 2*j^2 ≤ P)
    (p1 : 2*j^2-0.4*(C+j*(20/27-2*j/3))-0.04*(56/27-j^2-(4-j)^2/9) ≤ P) :
    3/5 < m := by
  by_contra! bad
  have lo : (10-20*j)/27-2*j^2+(P-2*j^2) ≤ (2-4*m)*C := by
    linarith only [del,mul_le_mul_of_nonneg_left hw (show 0 ≤ 1-2*j by linarith)]
  have low : (10-20*j)/27-2*j^2 ≤ (2-4*m)*C := by linarith only [lo,p0]
  have z := lower_end W m a j l
  by_cases h : m ≤ 1/4
  · have u := z (1/4) 0.575 0.13 hw hm ja hsp hk hl h (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    exact reject m j C 0 0.13 hj hm (by linarith) u cb low (by norm_num)
  by_cases g : m ≤ 3/8
  · have u := z (3/8) 0.62 0.185 hw hm ja hsp hk hl g (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    exact reject m j C (1/4) 0.185 hj (by linarith) (by linarith) u cb low (by norm_num)
  by_cases i : m ≤ 1/2
  · have u := z (1/2) 0.674 0.228 hw hm ja hsp hk hl i (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    exact reject m j C (3/8) 0.228 hj (by linarith) i u cb low (by norm_num)
  have cut : j ≤ 0.24 := by
    by_contra! b
    have aa : 0.69 < a := by
      by_contra! f
      linarith only [hsp,b,mul_nonneg (sub_nonneg.mpr f) (show 0 ≤ 4-10*j by linarith)]
    have ap : 0 ≤ a := hj.trans aj
    have lp : l ≤ 52/27-6*0.24 := by linarith
    linarith only [aa,hk,mul_le_mul_of_nonneg_left lp (show 0 ≤ 2*m*a by positivity),
      mul_le_mul_of_nonneg_right bad ap,
      mul_le_mul_of_nonneg_left hw (show 0 ≤ 2*a-1 by linarith)]
  have j2 := mul_nonneg (sub_nonneg.mpr cut) (show 0 ≤ 0.24+j by linarith)
  have neg : C < 0 := by
    by_contra! hC
    linarith only [low,cut,j2,mul_nonneg hC (show 0 ≤ 4*m-2 by linarith)]
  linarith only [lo,p1,cut,j2,mul_nonneg (sub_nonneg.mpr bad) (neg_nonneg.mpr neg.le)]

#print axioms three_fifths
end Variation.Station
namespace Project
set_option maxHeartbeats 3200000
-- j and a are the extreme occupations, with C and K the centered rows
-- of the joint occupation matrix (C bottom, K top).
theorem multiplier63 (W a j m C K R G P U : ℝ)
    (hw : 31/27 ≤ W) (hm : 3/5 < m) (hj : 0 ≤ j)
    (hsp : 56/27 ≤ 4*(a+j)-10*a*j) (ha : 2/5 ≤ a)
    (del : 2*((1-2*j)*W+2*m*C) ≤ 52/27-8*j+2*(C+56/27*j)+4*j^2-P)
    (p0 : 2*j^2 ≤ P)
    (p1 : 2*j^2-0.52*(C+j*(20/27-2*j/3))-0.0676*(56/27-j^2-(4-j)^2/9) ≤ P)
    (station : R=(1-2*a)*W+2*m*K) (r0 : 0 ≤ R)
    (prod : W-R ≤ 4*(1-a)*(a+G)) (gain : 6*G^2 ≤ 4*a^2-U)
    (cs : 2*a^2+2*1.31*(K+a*(20/27-2*a/3))-1.31^2*(56/27-a^2-(4-a)^2/9) ≤ U) :
    0.63 < m := by
  by_contra! mc
  have cut : 0.2268 < j := by
    by_contra! h
    have low : (10-20*j)/27-2*j^2+(P-2*j^2) ≤ (2-4*m)*C := by
      linarith only [del,mul_le_mul_of_nonneg_left hw (show 0 ≤ 1-2*j by linarith)]
    have j2 := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 0.2268+j by linarith)
    have neg : C < 0 := by
      by_contra! hC
      linarith only [low,p0,h,j2,mul_nonneg hC (show 0 ≤ 4*m-2 by linarith)]
    linarith only [low,p1,h,j2,mul_nonneg (sub_nonneg.mpr mc) (neg_nonneg.mpr neg.le)]
  have big : 0.6736 < a := by
    linarith only [hsp,mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr cut.le)]
  have kp : 0 ≤ K := by
    by_contra! neg
    linarith only [r0,station,mul_neg_of_pos_of_neg (show 0 < m by linarith) neg,
      mul_neg_of_neg_of_pos (show 1-2*a < 0 by linarith) (show 0 < W by linarith)]
  linarith only [big,station,prod,gain,cs,mul_le_mul_of_nonneg_right mc kp,
    mul_le_mul_of_nonneg_left hw (show 0 ≤ a by linarith),
    sq_nonneg (G-131/189*(1-a)),sq_nonneg (a-0.6736)]

#print axioms multiplier63
end Project
