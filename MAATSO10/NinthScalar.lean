import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
namespace Ninth
set_option maxHeartbeats 5000000

-- N=1. Each w_i is the squared norm of the i-th contraction of X wedge X.
theorem oneAxis (t w : ℝ)
    (hw : w ≤ 6*t*(1-t)) : w ≤ 6*t := by
  linarith only [hw,sq_nonneg t]

-- W splits orthogonally into the i-th part and the wedge square of B_i.
theorem top (W t w : ℝ)
    (hw : w ≤ 6*t*(1-t)) (hb : W-w ≤ 4*(1-t)^2) :
    W ≤ 6*(1-t) := by
  linarith only [hw,hb,sq_nonneg (1-t)]

theorem tail (W S wHead wTail : ℝ) (j : ℝ)
    (hs : wHead+wTail=8*W) (hh : wHead ≤ j*W)
    (ht : wTail ≤ 6*(4-S)) : (8-j)*W ≤ 6*(4-S) := by
  linarith only [hs,hh,ht]

-- v is a lower bound for W/6. R=r^2.
theorem spectral (a b c d e f g h i j D R v : ℝ)
    (ord : a ≥ b ∧ b ≥ c ∧ c ≥ d ∧ d ≥ e ∧ e ≥ f ∧ f ≥ g ∧ g ≥ h ∧ h ≥ i ∧ i ≥ j ∧ j ≥ 0)
    (sum : a+b+c+d+e+f+g+h+i+j=4)
    (pur : D=4-(a^2+b^2+c^2+d^2+e^2+f^2+g^2+h^2+i^2+j^2))
    (hv : 0 ≤ v) (hv2 : v ≤ 1/2)
    (top1 : a ≤ 1-v) (top3 : a+b+c ≤ 2+R)
    (top4 : a+b+c+d ≤ 7/2-3*v)
    (top5 : a+b+c+d+e ≤ 3+R) (fit : 3+R ≤ 4-3*v)
    (top6 : a+b+c+d+e+f ≤ 4-2*v)
    (top7 : a+b+c+d+e+f+g ≤ 4-v) :
    3/2-R+v*(1+2*R) ≤ D := by
  obtain ⟨ab,bc,cd,de,ef,fg,gh,hi,ij,j0⟩ := ord
  have top2 : a+b ≤ 2-2*v := by linarith only [top1,ab]
  have t3 : a+b+c ≤ 3-3*v := by linarith only [top1,ab,bc]
  have t5 : a+b+c+d+e ≤ 4-3*v := by linarith only [top5,fit]
  have t8 : a+b+c+d+e+f+g+h ≤ 4 := by linarith only [sum,ij,j0]
  have t9 : a+b+c+d+e+f+g+h+i ≤ 4 := by linarith only [sum,j0]
  have major : a^2+b^2+c^2+d^2+e^2+f^2+g^2+h^2+i^2+j^2 ≤
      (1-v)*(a+b+c)+(d+e)/2+v*(f+g+h) := by
    linarith only [mul_le_mul_of_nonneg_right top1 (sub_nonneg.mpr ab),
      mul_le_mul_of_nonneg_right top2 (sub_nonneg.mpr bc),
      mul_le_mul_of_nonneg_right t3 (sub_nonneg.mpr cd),
      mul_le_mul_of_nonneg_right top4 (sub_nonneg.mpr de),
      mul_le_mul_of_nonneg_right t5 (sub_nonneg.mpr ef),
      mul_le_mul_of_nonneg_right top6 (sub_nonneg.mpr fg),
      mul_le_mul_of_nonneg_right top7 (sub_nonneg.mpr gh),
      mul_le_mul_of_nonneg_right t8 (sub_nonneg.mpr hi),
      mul_le_mul_of_nonneg_right t9 (sub_nonneg.mpr ij),
      congrArg (fun x : ℝ => j*x) sum]
  linarith only [pur,major,mul_le_mul_of_nonneg_left top3 (sub_nonneg.mpr hv2),
    mul_le_mul_of_nonneg_left top5 (sub_nonneg.mpr hv2),mul_le_mul_of_nonneg_left t8 hv]

-- A specialization for r=9/20, N=1. The four axis caps are the only
-- inputs beyond order, normalization, and the two earlier spectrum bounds.
theorem fixedSpectrum (a b c d e f g h i j D W v : ℝ)
    (ord : a ≥ b ∧ b ≥ c ∧ c ≥ d ∧ d ≥ e ∧ e ≥ f ∧ f ≥ g ∧ g ≥ h ∧ h ≥ i ∧ i ≥ j ∧ j ≥ 0)
    (sum : a+b+c+d+e+f+g+h+i+j=4)
    (pur : D=4-(a^2+b^2+c^2+d^2+e^2+f^2+g^2+h^2+i^2+j^2))
    (t1 : W ≤ 6*(1-a)) (t3 : a+b+c ≤ 2.2025)
    (t5 : a+b+c+d+e ≤ 3.2025)
    (t6 : 2*W ≤ 6*(4-(a+b+c+d+e+f)))
    (t7 : W ≤ 6*(4-(a+b+c+d+e+f+g)))
    (hv : 0 ≤ v) (hc : v ≤ 3/16) (hw : 6*v ≤ W) :
    1.2975+1.405*v ≤ D := by
  have t4 : a+b+c+d ≤ 7/2-3*v := by
    obtain ⟨ab,bc,cd,_⟩ := ord
    linarith only [ab,bc,cd,t3,hc]
  have z := spectral a b c d e f g h i j D 0.2025 v ord sum pur hv
    (by linarith only [hc]) (by linarith only [hw,t1]) (by linarith only [t3])
    t4 (by linarith only [t5]) (by linarith only [hc])
    (by linarith only [t6,hw]) (by linarith only [t7,hw])
  linarith only [z]

-- Young: ||A+B||² ≤ 5||A||² + (5/4)||B||².
theorem residual (D W DZ WZ s0 s1 s2 : ℝ)
    (s : s0+s1+s2=319/400) (h1 : 0 ≤ s1) (hz : 3/4 ≤ s2)
    (hd : D=DZ+(9/20)^2*(8*s0+6*s1+4*s2))
    (hw : 4*WZ ≤ 3*DZ)
    (hy : W ≤ 5*4*(9/20)^2*s0+(5/4)*WZ) :
    W ≤ 0.9375*D-0.449296875 := by
  linarith only [s,h1,hz,hd,hw,hy]

theorem exclude (D W P : ℝ) (hw : 0 ≤ W) (hp : P=2*D-W)
    (spec : ∀ v : ℝ, 0 ≤ v → v ≤ 3/16 → 6*v ≤ W → 1.2975+1.405*v ≤ D)
    (upper : W ≤ 0.9375*D-0.449296875) :
    2.07 < P := by
  by_cases hs : W ≤ 9/8
  · have m := spec (W/6) (by linarith) (by linarith) (by linarith)
    linarith only [hp,upper,m]
  · have m := spec (3/16) (by norm_num) (by norm_num) (by linarith)
    linarith only [hp,upper,m]

-- Strengthened single-axis and tail bounds supplied by the geometry.
theorem stronger (a b c d e f g h i j D W P : ℝ)
    (ord : a ≥ b ∧ b ≥ c ∧ c ≥ d ∧ d ≥ e ∧ e ≥ f ∧ f ≥ g ∧ g ≥ h ∧ h ≥ i ∧ i ≥ j ∧ j ≥ 0)
    (sum : a+b+c+d+e+f+g+h+i+j=4)
    (pur : D=4-(a^2+b^2+c^2+d^2+e^2+f^2+g^2+h^2+i^2+j^2))
    (t3 : a+b+c ≤ 2.2025)
    (t5 : a+b+c+d+e ≤ 3.2025)
    (t1 : W ≤ 6*a*(1-a)+2*(1-a)^2)
    (t6 : 2*W ≤ 6*(4-(a+b+c+d+e+f))-1.5*(4-(a+b+c+d+e+f))^2)
    (t7 : W ≤ 6*(4-(a+b+c+d+e+f+g))-2*(4-(a+b+c+d+e+f+g))^2)
    (hw : 0 ≤ W) (hp : P=2*D-W)
    (upper : W ≤ 0.9375*D-0.449296875) :
    2.104 < P := by
  by_contra ht
  have ep := le_of_not_gt ht
  have start : 0.92 < W := by
    by_contra hx
    have m := fixedSpectrum a b c d e f g h i j D W (W/6) ord sum pur
      (by linarith only [t1,sq_nonneg (1-a)]) t3 t5
      (by linarith only [t6,sq_nonneg (4-(a+b+c+d+e+f))])
      (by linarith only [t7,sq_nonneg (4-(a+b+c+d+e+f+g))])
      (by linarith only [hw]) (by linarith only [le_of_not_gt hx]) (by linarith)
    linarith only [m,hp,ep,le_of_not_gt hx]
  obtain ⟨ab,bc,cd,de,ef,fg,gh,hi,ij,j0⟩ := ord
  have t4 : a+b+c+d ≤ 2.937 := by linarith only [ab,bc,cd,t3]
  have t8 : a+b+c+d+e+f+g+h ≤ 4 := by linarith only [sum,ij,j0]
  have t9 : a+b+c+d+e+f+g+h+i ≤ 4 := by linarith only [sum,j0]
  have step1 : 0.9795 < W := by
    have h1 : a ≤ 0.8267 := by linarith only [start,t1,sq_nonneg (a-0.8267)]
    have h6 : a+b+c+d+e+f ≤ 3.6654 := by linarith only [start,t6,sq_nonneg (a+b+c+d+e+f-3.6654)]
    have h7 : a+b+c+d+e+f+g ≤ 3.838 := by linarith only [start,t7,sq_nonneg (a+b+c+d+e+f+g-3.838)]
    have h2 : a+b ≤ 2*0.8267 := by linarith only [ab,h1]
    by_contra hx
    linarith only [ab,
      bc,
      cd,
      de,
      ef,
      fg,
      gh,
      hi,
      ij,
      j0,
      h1,
      h2,
      t3,
      t4,
      t5,
      h6,
      h7,
      t8,
      t9,
      hp,
      ep,
      pur,
      le_of_not_gt hx,
      congrArg (fun x : ℝ => j*x) sum,
      mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr ab),
      mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr bc),
      mul_le_mul_of_nonneg_right t3 (sub_nonneg.mpr cd),
      mul_le_mul_of_nonneg_right t4 (sub_nonneg.mpr de),
      mul_le_mul_of_nonneg_right t5 (sub_nonneg.mpr ef),
      mul_le_mul_of_nonneg_right h6 (sub_nonneg.mpr fg),
      mul_le_mul_of_nonneg_right h7 (sub_nonneg.mpr gh),
      mul_le_mul_of_nonneg_right t8 (sub_nonneg.mpr hi),
      mul_le_mul_of_nonneg_right t9 (sub_nonneg.mpr ij)]
  have step2 : 1.0088 < W := by
    have h1 : a ≤ 0.8136 := by linarith only [step1,t1,sq_nonneg (a-0.8136)]
    have h6 : a+b+c+d+e+f ≤ 3.6414 := by linarith only [step1,t6,sq_nonneg (a+b+c+d+e+f-3.6414)]
    have h7 : a+b+c+d+e+f+g ≤ 3.8268 := by linarith only [step1,t7,sq_nonneg (a+b+c+d+e+f+g-3.8268)]
    have h2 : a+b ≤ 2*0.8136 := by linarith only [ab,h1]
    by_contra hx
    linarith only [ab,
      bc,
      cd,
      de,
      ef,
      fg,
      gh,
      hi,
      ij,
      j0,
      h1,
      h2,
      t3,
      t4,
      t5,
      h6,
      h7,
      t8,
      t9,
      hp,
      ep,
      pur,
      le_of_not_gt hx,
      congrArg (fun x : ℝ => j*x) sum,
      mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr ab),
      mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr bc),
      mul_le_mul_of_nonneg_right t3 (sub_nonneg.mpr cd),
      mul_le_mul_of_nonneg_right t4 (sub_nonneg.mpr de),
      mul_le_mul_of_nonneg_right t5 (sub_nonneg.mpr ef),
      mul_le_mul_of_nonneg_right h6 (sub_nonneg.mpr fg),
      mul_le_mul_of_nonneg_right h7 (sub_nonneg.mpr gh),
      mul_le_mul_of_nonneg_right t8 (sub_nonneg.mpr hi),
      mul_le_mul_of_nonneg_right t9 (sub_nonneg.mpr ij)]
  have step3 : False := by
    have h1 : a ≤ 0.8071 := by linarith only [step2,t1,sq_nonneg (a-0.8071)]
    have h6 : a+b+c+d+e+f ≤ 3.6294 := by linarith only [step2,t6,sq_nonneg (a+b+c+d+e+f-3.6294)]
    have h7 : a+b+c+d+e+f+g ≤ 3.8213 := by linarith only [step2,t7,sq_nonneg (a+b+c+d+e+f+g-3.8213)]
    have h2 : a+b ≤ 2*0.8071 := by linarith only [ab,h1]
    linarith only [ab,
      bc,
      cd,
      de,
      ef,
      fg,
      gh,
      hi,
      ij,
      j0,
      h1,
      h2,
      t3,
      t4,
      t5,
      h6,
      h7,
      t8,
      t9,
      hp,
      ep,
      pur,
      upper,
      congrArg (fun x : ℝ => j*x) sum,
      mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr ab),
      mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr bc),
      mul_le_mul_of_nonneg_right t3 (sub_nonneg.mpr cd),
      mul_le_mul_of_nonneg_right t4 (sub_nonneg.mpr de),
      mul_le_mul_of_nonneg_right t5 (sub_nonneg.mpr ef),
      mul_le_mul_of_nonneg_right h6 (sub_nonneg.mpr fg),
      mul_le_mul_of_nonneg_right h7 (sub_nonneg.mpr gh),
      mul_le_mul_of_nonneg_right t8 (sub_nonneg.mpr hi),
      mul_le_mul_of_nonneg_right t9 (sub_nonneg.mpr ij)]
  exact step3
end Ninth
namespace Ninth
set_option maxHeartbeats 1500000
theorem cap (a W w : ℝ) (hw : w ≤ 6*a*(1-a)) (hb : W-w ≤ 2*(1-a)^2) :
    W ≤ 6*a*(1-a)+2*(1-a)^2 := by linarith

theorem six (W S g h i j : ℝ) (hs : 4-S=g+h+i+j)
    (ht : 2*W ≤ 6*(g*(1-g)+h*(1-h)+i*(1-i)+j*(1-j))) :
    2*W ≤ 6*(4-S)-1.5*(4-S)^2 := by
  rw [hs]
  linarith only [ht,sq_nonneg (g-h),sq_nonneg (g-i),sq_nonneg (g-j),
    sq_nonneg (h-i),sq_nonneg (h-j),sq_nonneg (i-j)]
theorem seven (W S h i j : ℝ) (hs : 4-S=h+i+j)
    (ht : W ≤ 6*(h*(1-h)+i*(1-i)+j*(1-j))) :
    W ≤ 6*(4-S)-2*(4-S)^2 := by
  rw [hs]
  linarith only [ht,sq_nonneg (h-i),sq_nonneg (h-j),sq_nonneg (i-j)]
theorem energy (P : ℝ) (hp : 2.104 < P) :
    0.00006621 <
    0.08355109347883612*P-0.14786264428575807*2+0.03*2^2 := by
  linarith
end Ninth
