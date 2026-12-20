import BridgeCheck.Spectral
noncomputable section
namespace MAAT.Bridge
set_option maxHeartbeats 3200000
lemma pos_gap (l : Frame3) (r : Row) {k : ℝ} (hk : 0 ≤ k) (p : 4*W l ≤ k^2) :
    angle l*(3.5-angle l)*axis r+(4-angle l-k-W l-2*angle l*W l)*sq (center r)
    ≤ plus l r := by
  let z := prod (center (vec l)) (center r)
  have d : z^2 ≤ 3*W l*sq (center r) := by
    rw [← (shape l).2.2.2.2];exact dot_bound _ _
  have young : 0 ≤ 0.5*axis r+2/3*z^2+2*mean r*z := by
    unfold axis;linarith only [sq_nonneg (3*mean r+2*z)]
  have t := (shape l).1
  rw [expandP]
  linarith only [mul_nonneg t young,d,mul_le_mul_of_nonneg_left d t,(abs_le.mp (tri_bound l (center r) hk p)).2]

lemma neg_gap (l : Frame3) (r : Row) {k : ℝ} (hk : 0 ≤ k) (p : 4*W l ≤ k^2) :
    (2-(angle l)^2)*axis r+(2+angle l-k-3*W l)*sq (center r) ≤ minus l r := by
  let z := prod (center (vec l)) (center r)
  have d : z^2 ≤ 3*W l*sq (center r) := by
    rw [← (shape l).2.2.2.2];exact dot_bound _ _
  have young : 0 ≤ axis r+z^2/3-2*mean r*z := by
    unfold axis;linarith only [sq_nonneg (3*mean r-z)]
  have t := (shape l).1
  have sm : 0 ≤ 2-angle l := by linarith only [(shape l).2.1]
  have ax : 0 ≤ axis r := by unfold axis; positivity
  rw [expandM]
  linarith only [mul_nonneg sm young,d,mul_nonneg t ax,mul_nonneg t (sq_nonneg z),
     (abs_le.mp (tri_bound l (center r) hk p)).1]

lemma pos_coarse (l : Frame3) (r : Row) :
    2.5*angle l*axis r + 0.25*sq (center r) ≤ plus l r := by
  obtain ⟨t,u,v,w,_⟩ := shape l
  have g := pos_gap l r (k:=1.65) (by norm_num) (by linarith only [w])
  have b : 0.25 ≤ 4-angle l-1.65-W l-2*angle l*W l := by
    linarith only [u,w,mul_le_mul u w v (by norm_num)]
  have a : 0 ≤ axis r := by unfold axis;positivity
  linarith only [g,mul_le_mul_of_nonneg_right b (sqpos (center r)),
    mul_nonneg (mul_nonneg t (show 0 ≤ 1-angle l by linarith only [u])) a]

lemma fine (l : Frame3) (r : Row) {a k b : ℝ} (ht : angle l ≤ a)
    (pa : 0 ≤ a) (pk : 0 ≤ k) (ka : 8*a ≤ k^2)
    (h1 : b ≤ 4-a-k-2*a-4*a*a) (h2 : b ≤ 2-a^2) (h3 : b ≤ 2-k-6*a) :
    (3.5-a)*angle l*axis r + b*sq (center r) ≤ plus l r ∧ b*sq r ≤ minus l r := by
  have t := (shape l).1
  have w : W l ≤ 2*a := by unfold W; linarith only [ht,sq_nonneg (angle l)]
  have p : 4*W l ≤ k^2 := by linarith only [ka,w]
  have g := pos_gap l r pk p
  have n := neg_gap l r pk p
  have ax : 0 ≤ axis r := by unfold axis;positivity
  have d : b ≤ 4-angle l-k-W l-2*angle l*W l := by
    linarith only [h1,ht,w,mul_le_mul ht w (shape l).2.2.1 pa]
  constructor
  · linarith only [g,mul_le_mul_of_nonneg_right d (sqpos (center r)),
      mul_nonneg (mul_nonneg t (sub_nonneg.mpr ht)) ax]
  · rw [centered r]
    have z : b ≤ 2-(angle l)^2 := by linarith only [h2,pow_le_pow_left₀ t ht 2]
    have u : b ≤ 2+angle l-k-3*W l := by linarith only [h3,w,t]
    linarith only [n,mul_le_mul_of_nonneg_right z ax,mul_le_mul_of_nonneg_right u (sqpos (center r))]

theorem cloud_spectrum (l : Frame3) (r : Row) (h : angle l ≤ 0.03) :
    3.47*angle l*axis r + 1.22*sq (center r) ≤ plus l r ∧ 1.22*sq r ≤ minus l r := by
  convert fine l r (k:=0.49) (b:=1.22) h (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) using 2; ring

theorem sharp_spectrum (l : Frame3) (r : Row) (h : angle l ≤ 0.014) :
    3.486*angle l*axis r + 1.56*sq (center r) ≤ plus l r ∧ 1.56*sq r ≤ minus l r := by
  convert fine l r (k:=0.335) (b:=1.56) h (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) using 2; ring

theorem bad_angle : ∃ (l : Frame3) (r : Row), 0.03 < angle l ∧
    minus l r < 0.7*Real.sqrt 3*sq r := by
  let z := Real.sqrt (3/2)
  have hz : z^2=3/2 := Real.sq_sqrt (by norm_num)
  have h : 0 ≤ z := Real.sqrt_nonneg _
  let l : Frame3 := ⟨z,z,0,h,h,le_rfl,by linarith only [hz]⟩
  refine ⟨l,⟨1,1,-1⟩,?_⟩
  simp only [l,angle,mean,vec,minus,prod,sq,triple]
  constructor
  · linarith only [hz,sq_nonneg (z-1.4)]
  · have hs : 1.73 ≤ Real.sqrt 3 := by
      by_contra! p
      linarith only [Real.sq_sqrt (show (0:ℝ)≤3 by norm_num),
         mul_pos (sub_pos.mpr p) (show 0 < 1.73+Real.sqrt 3 by positivity)]
    have hl : 1.22 ≤ z := by
      by_contra! p
      linarith only [hz,mul_pos (sub_pos.mpr p) (show 0 < 1.22+z by linarith only [h])]
    linarith only [hs,hz,hl]
end MAAT.Bridge
#print axioms MAAT.Bridge.cloud_spectrum
#print axioms MAAT.Bridge.sharp_spectrum
#print axioms MAAT.Bridge.bad_angle
