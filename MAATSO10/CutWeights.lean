import MAATSO10.Twelfth

/-! A rational partition of the two occupation ratios, without division.
Each leaf chooses two independent Young weights. -/
noncomputable section
namespace MAAT.Fock.Cut
open MAAT.Cone MAAT.Heavy MAAT.Fock.Tail
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

lemma weighted (s : ℝ) (hs : 0 < s) (x y : Space) :
    en (x+y) ≤ (1+s)*en x + (1+1/s)*en y := by
  simp only [en,br,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [Pi.add_apply]
  apply le_of_mul_le_mul_left _ hs
  field_simp
  linarith only [sq_nonneg (s*x z-y z)]

def Test (_n u a b c d W : ℝ) : Prop :=
  ∀ s t : ℝ, 0 < s → s ≤ t →
    W ≤ 4*(1+s)*a*c + 4*(1+t)*a*d + 1.8*(1+1/t)*u^2 + 1.8*(1/s-1/t)*b^2

lemma test (X : Four) : Test (N X) (N (U X)) (massAt X 0) (massAt X 1)
    (massAt X 2) (massAt X 3+massAt X 4) (wedgeSq X) := by
  intro s t hs st
  have ht := hs.trans_le st
  have hi : 0 ≤ 1/s-1/t := sub_nonneg.mpr (one_div_le_one_div_of_le hs st)
  have he := (energy X).1
  have hj : en (J2 X) ≤ 4*massAt X 0*massAt X 2 := by_head X (block X 2)
  have hg := by_head X (high X)
  rw [(totals X).2.2.1] at hg
  have hk : 5*en (K X) ≤ 9*(massAt X 1)^2 := rest_cap _
  have hv := rest_cap (U X)
  rw [(energy X).2.1] at hv
  change en (G2 X) ≤ 4*massAt X 0*(massAt X 3+massAt X 4) at hg
  linarith only [he,weighted s hs (J2 X) (K X),weighted t ht (G2 X) (restY X),
    mul_le_mul_of_nonneg_left hj (show 0 ≤ 1+s by positivity),
    mul_le_mul_of_nonneg_left hg (show 0 ≤ 1+t by positivity),
    mul_le_mul_of_nonneg_left hk hi,
    mul_le_mul_of_nonneg_left hv (show 0 ≤ 1+1/t by positivity)]

private lemma box_0 {n u a b c d W : ℝ} (h : Test n u a b c d W)
    (hn : n = a+u) (hu : u = b+c+d) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (g0 : 0*n ≤ a) (g1 : a ≤ 0.5*n) (g2 : 0*u ≤ b) (g3 : b ≤ 0.25*u) :
    W ≤ 2.2*n*(b+2*c+3*d) := by
  have hu0 : 0 ≤ u := by linarith
  have hn0 : 0 ≤ n := by linarith
  have g := h (1/4) (27/20) (by norm_num) (by norm_num)
  norm_num at g
  subst n u
  nlinarith only [g,ha,hb,hc,hd,hu0,hn0,g0,g1,g2,g3]

private lemma box_1 {n u a b c d W : ℝ} (h : Test n u a b c d W)
    (hn : n = a+u) (hu : u = b+c+d) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (g0 : 0.5*n ≤ a) (g1 : a ≤ 0.75*n) (g2 : 0*u ≤ b) (g3 : b ≤ 0.125*u) :
    W ≤ 2.2*n*(b+2*c+3*d) := by
  have hu0 : 0 ≤ u := by linarith
  have hn0 : 0 ≤ n := by linarith
  have g := h (3/40) (17/20) (by norm_num) (by norm_num)
  norm_num at g
  subst n u
  nlinarith only [g,ha,hb,hc,hd,hu0,hn0,g0,g1,g2,g3]

private lemma box_2 {n u a b c d W : ℝ} (h : Test n u a b c d W)
    (hn : n = a+u) (hu : u = b+c+d) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (g0 : 0.75*n ≤ a) (g1 : a ≤ 1*n) (g2 : 0*u ≤ b) (g3 : b ≤ 0.125*u) :
    W ≤ 2.2*n*(b+2*c+3*d) := by
  have hu0 : 0 ≤ u := by linarith
  have hn0 : 0 ≤ n := by linarith
  have g := h (1/20) (3/5) (by norm_num) (by norm_num)
  norm_num at g
  subst n u
  nlinarith only [g,ha,hb,hc,hd,hu0,hn0,g0,g1,g2,g3]

private lemma box_3 {n u a b c d W : ℝ} (h : Test n u a b c d W)
    (hn : n = a+u) (hu : u = b+c+d) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (g0 : 0.5*n ≤ a) (g1 : a ≤ 0.625*n) (g2 : 0.125*u ≤ b) (g3 : b ≤ 0.25*u) :
    W ≤ 2.2*n*(b+2*c+3*d) := by
  have hu0 : 0 ≤ u := by linarith
  have hn0 : 0 ≤ n := by linarith
  have g := h (1/5) (11/10) (by norm_num) (by norm_num)
  norm_num at g
  subst n u
  nlinarith only [g,ha,hb,hc,hd,hu0,hn0,g0,g1,g2,g3]

private lemma box_4 {n u a b c d W : ℝ} (h : Test n u a b c d W)
    (hn : n = a+u) (hu : u = b+c+d) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (g0 : 0.625*n ≤ a) (g1 : a ≤ 0.75*n) (g2 : 0.125*u ≤ b) (g3 : b ≤ 0.25*u) :
    W ≤ 2.2*n*(b+2*c+3*d) := by
  have hu0 : 0 ≤ u := by linarith
  have hn0 : 0 ≤ n := by linarith
  have g := h (3/20) (9/10) (by norm_num) (by norm_num)
  norm_num at g
  subst n u
  nlinarith only [g,ha,hb,hc,hd,hu0,hn0,g0,g1,g2,g3]

private lemma box_5 {n u a b c d W : ℝ} (h : Test n u a b c d W)
    (hn : n = a+u) (hu : u = b+c+d) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (g0 : 0.75*n ≤ a) (g1 : a ≤ 1*n) (g2 : 0.125*u ≤ b) (g3 : b ≤ 0.25*u) :
    W ≤ 2.2*n*(b+2*c+3*d) := by
  have hu0 : 0 ≤ u := by linarith
  have hn0 : 0 ≤ n := by linarith
  have g := h (1/10) (7/10) (by norm_num) (by norm_num)
  norm_num at g
  subst n u
  nlinarith only [g,ha,hb,hc,hd,hu0,hn0,g0,g1,g2,g3]

private lemma box_6 {n u a b c d W : ℝ} (h : Test n u a b c d W)
    (hn : n = a+u) (hu : u = b+c+d) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (g0 : 0*n ≤ a) (g1 : a ≤ 0.5*n) (g2 : 0.25*u ≤ b) (g3 : b ≤ 0.375*u) :
    W ≤ 2.2*n*(b+2*c+3*d) := by
  have hu0 : 0 ≤ u := by linarith
  have hn0 : 0 ≤ n := by linarith
  have g := h (2/5) (3/2) (by norm_num) (by norm_num)
  norm_num at g
  subst n u
  nlinarith only [g,ha,hb,hc,hd,hu0,hn0,g0,g1,g2,g3]

private lemma box_7 {n u a b c d W : ℝ} (h : Test n u a b c d W)
    (hn : n = a+u) (hu : u = b+c+d) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (g0 : 0*n ≤ a) (g1 : a ≤ 0.5*n) (g2 : 0.375*u ≤ b) (g3 : b ≤ 0.4375*u) :
    W ≤ 2.2*n*(b+2*c+3*d) := by
  have hu0 : 0 ≤ u := by linarith
  have hn0 : 0 ≤ n := by linarith
  have g := h (21/40) (8/5) (by norm_num) (by norm_num)
  norm_num at g
  subst n u
  nlinarith only [g,ha,hb,hc,hd,hu0,hn0,g0,g1,g2,g3]

private lemma box_8 {n u a b c d W : ℝ} (h : Test n u a b c d W)
    (hn : n = a+u) (hu : u = b+c+d) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (g0 : 0*n ≤ a) (g1 : a ≤ 0.5*n) (g2 : 0.4375*u ≤ b) (g3 : b ≤ 0.5*u) :
    W ≤ 2.2*n*(b+2*c+3*d) := by
  have hu0 : 0 ≤ u := by linarith
  have hn0 : 0 ≤ n := by linarith
  have g := h (13/20) (7/4) (by norm_num) (by norm_num)
  norm_num at g
  subst n u
  nlinarith only [g,ha,hb,hc,hd,hu0,hn0,g0,g1,g2,g3]

private lemma box_9 {n u a b c d W : ℝ} (h : Test n u a b c d W)
    (hn : n = a+u) (hu : u = b+c+d) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (g0 : 0.5*n ≤ a) (g1 : a ≤ 0.625*n) (g2 : 0.25*u ≤ b) (g3 : b ≤ 0.3125*u) :
    W ≤ 2.2*n*(b+2*c+3*d) := by
  have hu0 : 0 ≤ u := by linarith
  have hn0 : 0 ≤ n := by linarith
  have g := h (1/4) (23/20) (by norm_num) (by norm_num)
  norm_num at g
  subst n u
  nlinarith only [g,ha,hb,hc,hd,hu0,hn0,g0,g1,g2,g3]

private lemma box_10 {n u a b c d W : ℝ} (h : Test n u a b c d W)
    (hn : n = a+u) (hu : u = b+c+d) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (g0 : 0.5*n ≤ a) (g1 : a ≤ 0.625*n) (g2 : 0.3125*u ≤ b) (g3 : b ≤ 0.375*u) :
    W ≤ 2.2*n*(b+2*c+3*d) := by
  have hu0 : 0 ≤ u := by linarith
  have hn0 : 0 ≤ n := by linarith
  have g := h (7/20) (5/4) (by norm_num) (by norm_num)
  norm_num at g
  subst n u
  nlinarith only [g,ha,hb,hc,hd,hu0,hn0,g0,g1,g2,g3]

private lemma box_11 {n u a b c d W : ℝ} (h : Test n u a b c d W)
    (hn : n = a+u) (hu : u = b+c+d) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (g0 : 0.5*n ≤ a) (g1 : a ≤ 0.53125*n) (g2 : 0.375*u ≤ b) (g3 : b ≤ 0.5*u) :
    W ≤ 2.2*n*(b+2*c+3*d) := by
  have hu0 : 0 ≤ u := by linarith
  have hn0 : 0 ≤ n := by linarith
  have g := h (1/2) (31/20) (by norm_num) (by norm_num)
  norm_num at g
  subst n u
  nlinarith only [g,ha,hb,hc,hd,hu0,hn0,g0,g1,g2,g3]

private lemma box_12 {n u a b c d W : ℝ} (h : Test n u a b c d W)
    (hn : n = a+u) (hu : u = b+c+d) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (g0 : 0.53125*n ≤ a) (g1 : a ≤ 0.5625*n) (g2 : 0.375*u ≤ b) (g3 : b ≤ 0.5*u) :
    W ≤ 2.2*n*(b+2*c+3*d) := by
  have hu0 : 0 ≤ u := by linarith
  have hn0 : 0 ≤ n := by linarith
  have g := h (19/40) (29/20) (by norm_num) (by norm_num)
  norm_num at g
  subst n u
  nlinarith only [g,ha,hb,hc,hd,hu0,hn0,g0,g1,g2,g3]

private lemma box_13 {n u a b c d W : ℝ} (h : Test n u a b c d W)
    (hn : n = a+u) (hu : u = b+c+d) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (g0 : 0.5625*n ≤ a) (g1 : a ≤ 0.625*n) (g2 : 0.375*u ≤ b) (g3 : b ≤ 0.4375*u) :
    W ≤ 2.2*n*(b+2*c+3*d) := by
  have hu0 : 0 ≤ u := by linarith
  have hn0 : 0 ≤ n := by linarith
  have g := h (17/40) (13/10) (by norm_num) (by norm_num)
  norm_num at g
  subst n u
  nlinarith only [g,ha,hb,hc,hd,hu0,hn0,g0,g1,g2,g3]

private lemma box_14 {n u a b c d W : ℝ} (h : Test n u a b c d W)
    (hn : n = a+u) (hu : u = b+c+d) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (g0 : 0.5625*n ≤ a) (g1 : a ≤ 0.625*n) (g2 : 0.4375*u ≤ b) (g3 : b ≤ 0.5*u) :
    W ≤ 2.2*n*(b+2*c+3*d) := by
  have hu0 : 0 ≤ u := by linarith
  have hn0 : 0 ≤ n := by linarith
  have g := h (9/20) (27/20) (by norm_num) (by norm_num)
  norm_num at g
  subst n u
  nlinarith only [g,ha,hb,hc,hd,hu0,hn0,g0,g1,g2,g3]

private lemma box_15 {n u a b c d W : ℝ} (h : Test n u a b c d W)
    (hn : n = a+u) (hu : u = b+c+d) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (g0 : 0.625*n ≤ a) (g1 : a ≤ 0.6875*n) (g2 : 0.25*u ≤ b) (g3 : b ≤ 0.375*u) :
    W ≤ 2.2*n*(b+2*c+3*d) := by
  have hu0 : 0 ≤ u := by linarith
  have hn0 : 0 ≤ n := by linarith
  have g := h (1/4) (21/20) (by norm_num) (by norm_num)
  norm_num at g
  subst n u
  nlinarith only [g,ha,hb,hc,hd,hu0,hn0,g0,g1,g2,g3]

private lemma box_16 {n u a b c d W : ℝ} (h : Test n u a b c d W)
    (hn : n = a+u) (hu : u = b+c+d) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (g0 : 0.625*n ≤ a) (g1 : a ≤ 0.6875*n) (g2 : 0.375*u ≤ b) (g3 : b ≤ 0.5*u) :
    W ≤ 2.2*n*(b+2*c+3*d) := by
  have hu0 : 0 ≤ u := by linarith
  have hn0 : 0 ≤ n := by linarith
  have g := h (7/20) (23/20) (by norm_num) (by norm_num)
  norm_num at g
  subst n u
  nlinarith only [g,ha,hb,hc,hd,hu0,hn0,g0,g1,g2,g3]

private lemma box_17 {n u a b c d W : ℝ} (h : Test n u a b c d W)
    (hn : n = a+u) (hu : u = b+c+d) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (g0 : 0.6875*n ≤ a) (g1 : a ≤ 0.75*n) (g2 : 0.25*u ≤ b) (g3 : b ≤ 0.5*u) :
    W ≤ 2.2*n*(b+2*c+3*d) := by
  have hu0 : 0 ≤ u := by linarith
  have hn0 : 0 ≤ n := by linarith
  have g := h (1/4) (1) (by norm_num) (by norm_num)
  norm_num at g
  subst n u
  nlinarith only [g,ha,hb,hc,hd,hu0,hn0,g0,g1,g2,g3]

private lemma box_18 {n u a b c d W : ℝ} (h : Test n u a b c d W)
    (hn : n = a+u) (hu : u = b+c+d) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (g0 : 0.75*n ≤ a) (g1 : a ≤ 1*n) (g2 : 0.25*u ≤ b) (g3 : b ≤ 0.5*u) :
    W ≤ 2.2*n*(b+2*c+3*d) := by
  have hu0 : 0 ≤ u := by linarith
  have hn0 : 0 ≤ n := by linarith
  have g := h (1/5) (4/5) (by norm_num) (by norm_num)
  norm_num at g
  subst n u
  nlinarith only [g,ha,hb,hc,hd,hu0,hn0,g0,g1,g2,g3]

private lemma box_19 {n u a b c d W : ℝ} (h : Test n u a b c d W)
    (hn : n = a+u) (hu : u = b+c+d) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (g0 : 0*n ≤ a) (g1 : a ≤ 0.25*n) (g2 : 0.5*u ≤ b) (g3 : b ≤ 0.75*u) :
    W ≤ 2.2*n*(b+2*c+3*d) := by
  have hu0 : 0 ≤ u := by linarith
  have hn0 : 0 ≤ n := by linarith
  have g := h (3/2) (7/2) (by norm_num) (by norm_num)
  norm_num at g
  subst n u
  nlinarith only [g,ha,hb,hc,hd,hu0,hn0,g0,g1,g2,g3]

private lemma box_20 {n u a b c d W : ℝ} (h : Test n u a b c d W)
    (hn : n = a+u) (hu : u = b+c+d) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (g0 : 0.25*n ≤ a) (g1 : a ≤ 0.375*n) (g2 : 0.5*u ≤ b) (g3 : b ≤ 0.625*u) :
    W ≤ 2.2*n*(b+2*c+3*d) := by
  have hu0 : 0 ≤ u := by linarith
  have hn0 : 0 ≤ n := by linarith
  have g := h (39/40) (49/20) (by norm_num) (by norm_num)
  norm_num at g
  subst n u
  nlinarith only [g,ha,hb,hc,hd,hu0,hn0,g0,g1,g2,g3]

private lemma box_21 {n u a b c d W : ℝ} (h : Test n u a b c d W)
    (hn : n = a+u) (hu : u = b+c+d) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (g0 : 0.375*n ≤ a) (g1 : a ≤ 0.4375*n) (g2 : 0.5*u ≤ b) (g3 : b ≤ 0.625*u) :
    W ≤ 2.2*n*(b+2*c+3*d) := by
  have hu0 : 0 ≤ u := by linarith
  have hn0 : 0 ≤ n := by linarith
  have g := h (17/20) (21/10) (by norm_num) (by norm_num)
  norm_num at g
  subst n u
  nlinarith only [g,ha,hb,hc,hd,hu0,hn0,g0,g1,g2,g3]

private lemma box_22 {n u a b c d W : ℝ} (h : Test n u a b c d W)
    (hn : n = a+u) (hu : u = b+c+d) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (g0 : 0.4375*n ≤ a) (g1 : a ≤ 0.5*n) (g2 : 0.5*u ≤ b) (g3 : b ≤ 0.5625*u) :
    W ≤ 2.2*n*(b+2*c+3*d) := by
  have hu0 : 0 ≤ u := by linarith
  have hn0 : 0 ≤ n := by linarith
  have g := h (7/10) (9/5) (by norm_num) (by norm_num)
  norm_num at g
  subst n u
  nlinarith only [g,ha,hb,hc,hd,hu0,hn0,g0,g1,g2,g3]

private lemma box_23 {n u a b c d W : ℝ} (h : Test n u a b c d W)
    (hn : n = a+u) (hu : u = b+c+d) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (g0 : 0.4375*n ≤ a) (g1 : a ≤ 0.5*n) (g2 : 0.5625*u ≤ b) (g3 : b ≤ 0.625*u) :
    W ≤ 2.2*n*(b+2*c+3*d) := by
  have hu0 : 0 ≤ u := by linarith
  have hn0 : 0 ≤ n := by linarith
  have g := h (4/5) (19/10) (by norm_num) (by norm_num)
  norm_num at g
  subst n u
  nlinarith only [g,ha,hb,hc,hd,hu0,hn0,g0,g1,g2,g3]

private lemma box_24 {n u a b c d W : ℝ} (h : Test n u a b c d W)
    (hn : n = a+u) (hu : u = b+c+d) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (g0 : 0.25*n ≤ a) (g1 : a ≤ 0.375*n) (g2 : 0.625*u ≤ b) (g3 : b ≤ 0.75*u) :
    W ≤ 2.2*n*(b+2*c+3*d) := by
  have hu0 : 0 ≤ u := by linarith
  have hn0 : 0 ≤ n := by linarith
  have g := h (51/40) (11/4) (by norm_num) (by norm_num)
  norm_num at g
  subst n u
  nlinarith only [g,ha,hb,hc,hd,hu0,hn0,g0,g1,g2,g3]

private lemma box_25 {n u a b c d W : ℝ} (h : Test n u a b c d W)
    (hn : n = a+u) (hu : u = b+c+d) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (g0 : 0.375*n ≤ a) (g1 : a ≤ 0.5*n) (g2 : 0.625*u ≤ b) (g3 : b ≤ 0.75*u) :
    W ≤ 2.2*n*(b+2*c+3*d) := by
  have hu0 : 0 ≤ u := by linarith
  have hn0 : 0 ≤ n := by linarith
  have g := h (1) (21/10) (by norm_num) (by norm_num)
  norm_num at g
  subst n u
  nlinarith only [g,ha,hb,hc,hd,hu0,hn0,g0,g1,g2,g3]

private lemma box_26 {n u a b c d W : ℝ} (h : Test n u a b c d W)
    (hn : n = a+u) (hu : u = b+c+d) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (g0 : 0.5*n ≤ a) (g1 : a ≤ 0.53125*n) (g2 : 0.5*u ≤ b) (g3 : b ≤ 0.625*u) :
    W ≤ 2.2*n*(b+2*c+3*d) := by
  have hu0 : 0 ≤ u := by linarith
  have hn0 : 0 ≤ n := by linarith
  have g := h (5/8) (33/20) (by norm_num) (by norm_num)
  norm_num at g
  subst n u
  nlinarith only [g,ha,hb,hc,hd,hu0,hn0,g0,g1,g2,g3]

private lemma box_27 {n u a b c d W : ℝ} (h : Test n u a b c d W)
    (hn : n = a+u) (hu : u = b+c+d) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (g0 : 0.53125*n ≤ a) (g1 : a ≤ 0.5625*n) (g2 : 0.5*u ≤ b) (g3 : b ≤ 0.625*u) :
    W ≤ 2.2*n*(b+2*c+3*d) := by
  have hu0 : 0 ≤ u := by linarith
  have hn0 : 0 ≤ n := by linarith
  have g := h (23/40) (31/20) (by norm_num) (by norm_num)
  norm_num at g
  subst n u
  nlinarith only [g,ha,hb,hc,hd,hu0,hn0,g0,g1,g2,g3]

private lemma box_28 {n u a b c d W : ℝ} (h : Test n u a b c d W)
    (hn : n = a+u) (hu : u = b+c+d) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (g0 : 0.5625*n ≤ a) (g1 : a ≤ 0.625*n) (g2 : 0.5*u ≤ b) (g3 : b ≤ 0.625*u) :
    W ≤ 2.2*n*(b+2*c+3*d) := by
  have hu0 : 0 ≤ u := by linarith
  have hn0 : 0 ≤ n := by linarith
  have g := h (1/2) (7/5) (by norm_num) (by norm_num)
  norm_num at g
  subst n u
  nlinarith only [g,ha,hb,hc,hd,hu0,hn0,g0,g1,g2,g3]

private lemma box_29 {n u a b c d W : ℝ} (h : Test n u a b c d W)
    (hn : n = a+u) (hu : u = b+c+d) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (g0 : 0.625*n ≤ a) (g1 : a ≤ 0.75*n) (g2 : 0.5*u ≤ b) (g3 : b ≤ 0.625*u) :
    W ≤ 2.2*n*(b+2*c+3*d) := by
  have hu0 : 0 ≤ u := by linarith
  have hn0 : 0 ≤ n := by linarith
  have g := h (17/40) (5/4) (by norm_num) (by norm_num)
  norm_num at g
  subst n u
  nlinarith only [g,ha,hb,hc,hd,hu0,hn0,g0,g1,g2,g3]

private lemma box_30 {n u a b c d W : ℝ} (h : Test n u a b c d W)
    (hn : n = a+u) (hu : u = b+c+d) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (g0 : 0.5*n ≤ a) (g1 : a ≤ 0.75*n) (g2 : 0.625*u ≤ b) (g3 : b ≤ 0.75*u) :
    W ≤ 2.2*n*(b+2*c+3*d) := by
  have hu0 : 0 ≤ u := by linarith
  have hn0 : 0 ≤ n := by linarith
  have g := h (3/4) (33/20) (by norm_num) (by norm_num)
  norm_num at g
  subst n u
  nlinarith only [g,ha,hb,hc,hd,hu0,hn0,g0,g1,g2,g3]

private lemma box_31 {n u a b c d W : ℝ} (h : Test n u a b c d W)
    (hn : n = a+u) (hu : u = b+c+d) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (g0 : 0.75*n ≤ a) (g1 : a ≤ 1*n) (g2 : 0.5*u ≤ b) (g3 : b ≤ 0.75*u) :
    W ≤ 2.2*n*(b+2*c+3*d) := by
  have hu0 : 0 ≤ u := by linarith
  have hn0 : 0 ≤ n := by linarith
  have g := h (13/40) (21/20) (by norm_num) (by norm_num)
  norm_num at g
  subst n u
  nlinarith only [g,ha,hb,hc,hd,hu0,hn0,g0,g1,g2,g3]

private lemma box_32 {n u a b c d W : ℝ} (h : Test n u a b c d W)
    (hn : n = a+u) (hu : u = b+c+d) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (g0 : 0*n ≤ a) (g1 : a ≤ 0.25*n) (g2 : 0.75*u ≤ b) (g3 : b ≤ 0.875*u) :
    W ≤ 2.2*n*(b+2*c+3*d) := by
  have hu0 : 0 ≤ u := by linarith
  have hn0 : 0 ≤ n := by linarith
  have g := h (3) (5) (by norm_num) (by norm_num)
  norm_num at g
  subst n u
  nlinarith only [g,ha,hb,hc,hd,hu0,hn0,g0,g1,g2,g3]

private lemma box_33 {n u a b c d W : ℝ} (h : Test n u a b c d W)
    (hn : n = a+u) (hu : u = b+c+d) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (g0 : 0.25*n ≤ a) (g1 : a ≤ 0.5*n) (g2 : 0.75*u ≤ b) (g3 : b ≤ 0.875*u) :
    W ≤ 2.2*n*(b+2*c+3*d) := by
  have hu0 : 0 ≤ u := by linarith
  have hn0 : 0 ≤ n := by linarith
  have g := h (3/2) (14/5) (by norm_num) (by norm_num)
  norm_num at g
  subst n u
  nlinarith only [g,ha,hb,hc,hd,hu0,hn0,g0,g1,g2,g3]

private lemma box_34 {n u a b c d W : ℝ} (h : Test n u a b c d W)
    (hn : n = a+u) (hu : u = b+c+d) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (g0 : 0*n ≤ a) (g1 : a ≤ 0.5*n) (g2 : 0.875*u ≤ b) (g3 : b ≤ 0.9375*u) :
    W ≤ 2.2*n*(b+2*c+3*d) := by
  have hu0 : 0 ≤ u := by linarith
  have hn0 : 0 ≤ n := by linarith
  have g := h (4) (5) (by norm_num) (by norm_num)
  norm_num at g
  subst n u
  nlinarith only [g,ha,hb,hc,hd,hu0,hn0,g0,g1,g2,g3]

private lemma box_35 {n u a b c d W : ℝ} (h : Test n u a b c d W)
    (hn : n = a+u) (hu : u = b+c+d) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (g0 : 0*n ≤ a) (g1 : a ≤ 0.5*n) (g2 : 0.9375*u ≤ b) (g3 : b ≤ 1*u) :
    W ≤ 2.2*n*(b+2*c+3*d) := by
  have hu0 : 0 ≤ u := by linarith
  have hn0 : 0 ≤ n := by linarith
  have g := h (8) (8) (by norm_num) (by norm_num)
  norm_num at g
  subst n u
  nlinarith only [g,ha,hb,hc,hd,hu0,hn0,g0,g1,g2,g3]

private lemma box_36 {n u a b c d W : ℝ} (h : Test n u a b c d W)
    (hn : n = a+u) (hu : u = b+c+d) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (g0 : 0.5*n ≤ a) (g1 : a ≤ 1*n) (g2 : 0.75*u ≤ b) (g3 : b ≤ 1*u) :
    W ≤ 2.2*n*(b+2*c+3*d) := by
  have hu0 : 0 ≤ u := by linarith
  have hn0 : 0 ≤ n := by linarith
  have g := h (1) (21/10) (by norm_num) (by norm_num)
  norm_num at g
  subst n u
  nlinarith only [g,ha,hb,hc,hd,hu0,hn0,g0,g1,g2,g3]

theorem cover {n u a b c d W : ℝ} (h : Test n u a b c d W)
    (hn : n = a+u) (hu : u = b+c+d) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    W ≤ 2.2*n*(b+2*c+3*d) := by
  rcases le_or_gt b (0.5*u) with k1|k1
  · rcases le_or_gt b (0.25*u) with k2|k2
    · rcases le_or_gt a (0.5*n) with k4|k4
      · exact box_0 h hn hu ha hb hc hd (by simpa using ha) k4 (by simpa using hb) k2
      · rcases le_or_gt b (0.125*u) with k9|k9
        · rcases le_or_gt a (0.75*n) with k18|k18
          · exact box_1 h hn hu ha hb hc hd k4.le k18 (by simpa using hb) k9
          · exact box_2 h hn hu ha hb hc hd k18.le (by linarith) (by simpa using hb) k9
        · rcases le_or_gt a (0.75*n) with k19|k19
          · rcases le_or_gt a (0.625*n) with k38|k38
            · exact box_3 h hn hu ha hb hc hd k4.le k38 k9.le k2
            · exact box_4 h hn hu ha hb hc hd k38.le k19 k9.le k2
          · exact box_5 h hn hu ha hb hc hd k19.le (by linarith) k9.le k2
    · rcases le_or_gt a (0.5*n) with k5|k5
      · rcases le_or_gt b (0.375*u) with k10|k10
        · exact box_6 h hn hu ha hb hc hd (by simpa using ha) k5 k2.le k10
        · rcases le_or_gt b (0.4375*u) with k21|k21
          · exact box_7 h hn hu ha hb hc hd (by simpa using ha) k5 k10.le k21
          · exact box_8 h hn hu ha hb hc hd (by simpa using ha) k5 k21.le k1
      · rcases le_or_gt a (0.75*n) with k11|k11
        · rcases le_or_gt a (0.625*n) with k22|k22
          · rcases le_or_gt b (0.375*u) with k44|k44
            · rcases le_or_gt b (0.3125*u) with k88|k88
              · exact box_9 h hn hu ha hb hc hd k5.le k22 k2.le k88
              · exact box_10 h hn hu ha hb hc hd k5.le k22 k88.le k44
            · rcases le_or_gt a (0.5625*n) with k89|k89
              · rcases le_or_gt a (0.53125*n) with k178|k178
                · exact box_11 h hn hu ha hb hc hd k5.le k178 k44.le k1
                · exact box_12 h hn hu ha hb hc hd k178.le k89 k44.le k1
              · rcases le_or_gt b (0.4375*u) with k179|k179
                · exact box_13 h hn hu ha hb hc hd k89.le k22 k44.le k179
                · exact box_14 h hn hu ha hb hc hd k89.le k22 k179.le k1
          · rcases le_or_gt a (0.6875*n) with k45|k45
            · rcases le_or_gt b (0.375*u) with k90|k90
              · exact box_15 h hn hu ha hb hc hd k22.le k45 k2.le k90
              · exact box_16 h hn hu ha hb hc hd k22.le k45 k90.le k1
            · exact box_17 h hn hu ha hb hc hd k45.le k11 k2.le k1
        · exact box_18 h hn hu ha hb hc hd k11.le (by linarith) k2.le k1
  · rcases le_or_gt b (0.75*u) with k3|k3
    · rcases le_or_gt a (0.5*n) with k6|k6
      · rcases le_or_gt a (0.25*n) with k12|k12
        · exact box_19 h hn hu ha hb hc hd (by simpa using ha) k12 k1.le k3
        · rcases le_or_gt b (0.625*u) with k25|k25
          · rcases le_or_gt a (0.375*n) with k50|k50
            · exact box_20 h hn hu ha hb hc hd k12.le k50 k1.le k25
            · rcases le_or_gt a (0.4375*n) with k101|k101
              · exact box_21 h hn hu ha hb hc hd k50.le k101 k1.le k25
              · rcases le_or_gt b (0.5625*u) with k203|k203
                · exact box_22 h hn hu ha hb hc hd k101.le k6 k1.le k203
                · exact box_23 h hn hu ha hb hc hd k101.le k6 k203.le k25
          · rcases le_or_gt a (0.375*n) with k51|k51
            · exact box_24 h hn hu ha hb hc hd k12.le k51 k25.le k3
            · exact box_25 h hn hu ha hb hc hd k51.le k6 k25.le k3
      · rcases le_or_gt a (0.75*n) with k13|k13
        · rcases le_or_gt b (0.625*u) with k26|k26
          · rcases le_or_gt a (0.625*n) with k52|k52
            · rcases le_or_gt a (0.5625*n) with k104|k104
              · rcases le_or_gt a (0.53125*n) with k208|k208
                · exact box_26 h hn hu ha hb hc hd k6.le k208 k1.le k26
                · exact box_27 h hn hu ha hb hc hd k208.le k104 k1.le k26
              · exact box_28 h hn hu ha hb hc hd k104.le k52 k1.le k26
            · exact box_29 h hn hu ha hb hc hd k52.le k13 k1.le k26
          · exact box_30 h hn hu ha hb hc hd k6.le k13 k26.le k3
        · exact box_31 h hn hu ha hb hc hd k13.le (by linarith) k1.le k3
    · rcases le_or_gt a (0.5*n) with k7|k7
      · rcases le_or_gt b (0.875*u) with k14|k14
        · rcases le_or_gt a (0.25*n) with k28|k28
          · exact box_32 h hn hu ha hb hc hd (by simpa using ha) k28 k3.le k14
          · exact box_33 h hn hu ha hb hc hd k28.le k7 k3.le k14
        · rcases le_or_gt b (0.9375*u) with k29|k29
          · exact box_34 h hn hu ha hb hc hd (by simpa using ha) k7 k14.le k29
          · exact box_35 h hn hu ha hb hc hd (by simpa using ha) k7 k29.le (by linarith)
      · exact box_36 h hn hu ha hb hc hd k7.le (by linarith) k3.le (by linarith)

theorem linear (X : Four) : wedgeSq X ≤ 2.2*N X*H X := by
  obtain ⟨hn,hu,_,hh⟩ := totals X
  have pos (i) : 0 ≤ massAt X i := nn _
  have g := cover (test X) hn (by linarith only [hu]) (pos 0) (pos 1) (pos 2)
    (add_nonneg (pos 3) (pos 4))
  rw [hh]
  linarith only [g,mul_nonneg (nn X) (pos 4)]

theorem stricter (X : Four) (hn : N X = 1) (hw : wedgeSq X = 0.71) :
    71/220 ≤ H X := by
  have g := linear X
  rw [hn,hw] at g
  linarith

end MAAT.Fock.Cut
