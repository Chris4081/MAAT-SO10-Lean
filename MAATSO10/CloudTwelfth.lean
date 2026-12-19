import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Twelfth
set_option maxHeartbeats 1500000

-- b = ‖X₁‖², p = ‖X₀∧X₂‖², q = ‖X₁∧X₁‖².
-- f = inner product of these two exterior products.
theorem cross (a b c p q f : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hp : p ≤ a*c) (hq : 5*q ≤ 9*b^2) (cs : f^2 ≤ p*q) (pos : 0 ≤ q) :
    4*f ≤ (a+7.2*c)*b := by
  have h : f^2 ≤ a*c*(1.8*b^2) := le_trans cs
    (le_trans (mul_le_mul_of_nonneg_right hp pos)
      (mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg ha hc)))
  have hn := mul_nonneg (show 0 ≤ a+7.2*c by linarith) hb
  by_contra ht
  have hh := mul_pos (sub_pos.mpr (lt_of_not_ge ht))
    (show 0 < 4*f+(a+7.2*c)*b by linarith)
  linarith only [hh,h,sq_nonneg ((a-7.2*c)*b)]

-- u=b+c+d+e, H=b+2c+3d+4e. Here H is the FOUR-axis sum.
theorem cuts (a b c d e u H W p q f v g : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hu : u=b+c+d+e) (ht : H=b+2*c+3*d+4*e)
    (hp : p ≤ a*c) (hq : 5*q ≤ 9*b^2) (cs : f^2 ≤ p*q) (pos : 0 ≤ q)
    (hv : 5*v ≤ 9*u^2) (hg : g ≤ a*(d+e))
    (youngAll : W ≤ 6*(p+g)+3*v)
    (youngHigh : W-(4*p+4*f+q) ≤ 6*g+3*(v-q)) :
    W ≤ 6*a*(H-u)+5.4*u^2 ∧
    W ≤ 2*a*H+5.4*u^2+(3.6*H-a-3.6*b)*b := by
  have f1 := cross a b c p q f ha hb hc hp hq cs pos
  have aux := mul_le_mul_of_nonneg_right (show 2*c ≤ H-b by linarith) hb
  rw [ht,hu] at *
  constructor
  · linarith only [youngAll,hp,hg,hv,mul_nonneg ha hd,mul_nonneg ha he]
  · linarith only [youngHigh,f1,aux,hp,hg,hv,pos,mul_nonneg ha he]

-- Homogeneous certificate. H ≤ 0.295 N covers a neighborhood of the challenge.
theorem region (N H W a b u : ℝ)
    (hn : 0 ≤ N) (hb : 0 ≤ b) (hu : 0 ≤ u) (h : u ≤ H) (ha : a=N-u)
    (bound : H ≤ 0.295*N)
    (all : W ≤ 6*a*(H-u)+5.4*u^2)
    (high : W ≤ 2*a*H+5.4*u^2+(3.6*H-a-3.6*b)*b) :
    W ≤ 0.70524*N^2 := by
  rw [ha] at all high
  have an := sub_nonneg.mpr (show u ≤ N by linarith)
  by_cases small : u ≤ 0.19*N
  · have aux : 3.6*H-(N-u) ≤ 0.252*N := by linarith
    have slack := mul_le_mul_of_nonneg_right aux hb
    have endpts := mul_nonneg hu (sub_nonneg.mpr small)
    linarith only [high,slack,sq_nonneg (b-0.035*N),endpts,
      mul_le_mul_of_nonneg_right small hn,mul_le_mul_of_nonneg_right bound an,sq_nonneg N]
  · have mid := mul_nonneg (sub_nonneg.mpr (le_of_not_ge small))
      (sub_nonneg.mpr (le_trans h bound))
    linarith only [all,mid,mul_le_mul_of_nonneg_right (le_of_not_ge small) hn,
      mul_le_mul_of_nonneg_right bound an]

theorem tight (N H W a b u : ℝ)
    (hn : 0 ≤ N) (hb : 0 ≤ b) (hu : 0 ≤ u) (h : u ≤ H) (ha : a=N-u)
    (bound : H ≤ 0.288*N)
    (all : W ≤ 6*a*(H-u)+5.4*u^2)
    (high : W ≤ 2*a*H+5.4*u^2+(3.6*H-a-3.6*b)*b) :
    W ≤ 0.67122*N^2 := by
  rw [ha] at all high
  have an := sub_nonneg.mpr (show u ≤ N by linarith)
  by_cases small : u ≤ 0.19*N
  · have aux : 3.6*H-(N-u) ≤ 0.2304*N := by linarith
    have slack := mul_le_mul_of_nonneg_right aux hb
    have endpts := mul_nonneg hu (sub_nonneg.mpr small)
    linarith only [high,slack,sq_nonneg (b-0.032*N),endpts,
      mul_le_mul_of_nonneg_right small hn,mul_le_mul_of_nonneg_right bound an,sq_nonneg N]
  · have mid := mul_nonneg (sub_nonneg.mpr (le_of_not_ge small))
      (sub_nonneg.mpr (le_trans h bound))
    linarith only [all,mid,mul_le_mul_of_nonneg_right (le_of_not_ge small) hn,
      mul_le_mul_of_nonneg_right bound an]

theorem threshold (N D W P : ℝ) (n : N=1) (d : D=1.499252)
    (p : P=2*D-W) (w : W ≤ 0.67122*N^2) : 2.327284 ≤ P ∧ 2.322*N^2 < P := by
  rw [n] at w ⊢
  constructor <;> linarith


theorem challenge (N H W : ℝ) (n : N=1) (t : H=4*0.072)
    (cert : H ≤ 0.295*N → W ≤ 0.70524*N^2) : W < 0.71 := by
  have p := cert (by linarith)
  rw [n] at p
  linarith

end Twelfth
