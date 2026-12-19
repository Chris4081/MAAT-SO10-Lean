import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/- Scalar transfer theorem for kappa >= 12/5. No tensor facts imported.
n=N, p=P>0, c=|C|, r=norm of nearest simple form, d=distance.
Geometric hypotheses hD, hP, hC explained in README. -/
namespace Transfer
set_option maxHeartbeats 3000000
theorem stable (n p c r d K : ℝ)
    (hn : 0 ≤ n) (hp : 0 < p) (_hc : 0 ≤ c) (hr : 0 ≤ r) (hd : 0 ≤ d)
    (hs : n = r^2 + d^2)
    (hD : 5*n*d^2 ≤ 4*p)
    (hP : 8*r^2*d^2 ≤ p)
    (hC : c ≤ 3*r*d^2 + 5.59*d^3)
    (hK : 9 ≤ 8*(15+n)*K) :
    0 < 3*(n-1)^2 + 0.0835*p - 0.148*c + K*c^2 := by
  by_contra h
  have E := le_of_not_gt h
  have hn' : 0 ≤ 8*(15+n) := by linarith
  have coarse : 3*(n-1)^2 + 0.0835*p ≤ 0.148^2*2*(15+n)/9 := by
    apply le_of_mul_le_mul_left _ (show 0 < 8*(15+n) by linarith only [hn])
    linarith only [mul_le_mul_of_nonneg_left E hn',
      mul_le_mul_of_nonneg_right hK (sq_nonneg c),
      sq_nonneg (3*c - 4*0.148*(15+n)/3)]
  have hn2 : n ≤ 1.2 := by
    by_contra h1
    linarith only [coarse,hp,lt_of_not_ge h1,sq_nonneg (n-1.2)]
  have low : 0.2 < r^2 := by
    by_contra h1
    have hh : n-0.2 ≤ d^2 := by linarith [le_of_not_gt h1]
    linarith only [coarse,hD,mul_le_mul_of_nonneg_left hh hn,
       sq_nonneg (n- (6+0.0835*1.25*0.2+0.148^2*2/9)/(2*(3+0.0835*1.25)))]
  have big : 0.81 < r^2 := by
    by_contra h1
    have mid : 3*(n-1)^2 + 0.0835*8*r^2*(n-r^2) ≤ 0.148^2*2*(15+n)/9 := by
      rw [show n-r^2 = d^2 by linarith]
      linarith only [coarse,hP]
    have right : 0 < 3*(n-1)^2 + 0.0835*8*0.81*(n-0.81)-0.148^2*2*(15+n)/9 := by
      linarith only [sq_nonneg (n-(6-0.0835*8*0.81+0.148^2*2/9)/6)]
    have left : 0 < 3*(n-1)^2 + 0.0835*8*0.2*(n-0.2)-0.148^2*2*(15+n)/9 := by
      linarith only [sq_nonneg (n-(6-0.0835*8*0.2+0.148^2*2/9)/6)]
    have hi := sub_nonneg.mpr (le_of_not_gt h1)
    have lo := sub_pos.mpr low
    linarith only [mid,mul_pos lo right,mul_nonneg hi left.le,mul_nonneg hi lo.le]
  have r9 : 0.9 ≤ r := by
    by_contra h1
    nlinarith [lt_of_not_ge h1]
  have pd : 6.48*d^2 ≤ p := by
    linarith only [hP,mul_le_mul_of_nonneg_right big.le (sq_nonneg d)]
  have du : d ≤ 0.8 := by nlinarith
  have small : 3*r ≤ 0.417*8*r^2 := by
    nlinarith [mul_nonneg hr (sub_nonneg.mpr r9)]
  have cap : c ≤ (0.417+0.863*d)*p := by
    linarith only [hC,hP,mul_le_mul_of_nonneg_right small (sq_nonneg d),
      mul_le_mul_of_nonneg_left pd hd, mul_nonneg hd (sq_nonneg d)]
  have kp : 0 ≤ K := by
    by_contra h1
    linarith [mul_nonpos_of_nonneg_of_nonpos hn' (le_of_not_ge h1)]
  have kmin : 5/72 ≤ K := by
    linarith [mul_le_mul_of_nonneg_right hn2 kp]
  let q := c/p
  have qc : q*p = c := div_mul_cancel₀ _ hp.ne'
  have qu : q ≤ 0.417+0.863*d := by
    apply le_of_mul_le_mul_right _ hp
    rw [qc]
    exact cap
  have eq : q^2*p^2 = c^2 := by rw [← mul_pow, qc]
  have near : 0.0835-0.148*q+0.45*(d*q)^2 ≤ 0 := by
    apply le_of_mul_le_mul_right _ hp
    linarith only [E,sq_nonneg (n-1),qc,
      mul_le_mul_of_nonneg_right kmin (sq_nonneg c),eq,
      mul_le_mul_of_nonneg_right pd (mul_nonneg (sq_nonneg q) hp.le)]
  have pos : 0 ≤ 0.148-0.1485*d := by linarith
  linarith only [near,sq_nonneg (d*q-0.165),
    mul_le_mul_of_nonneg_left qu pos,sq_nonneg (d-0.0657995/(2*0.1281555))]
theorem coupling (n k : ℝ) (hn : 0 ≤ n) (hk : 12/5 ≤ k) :
    9 ≤ 8*(15+n)*(9*k/(8*(36+k*n))) := by
  have kn := mul_nonneg (show 0 ≤ k by linarith) hn
  rw [← mul_div_assoc, le_div_iff₀ (by linarith only [kn])]
  linarith only [hk]
#print axioms coupling
#print axioms stable

theorem benchmark (n p c r d k : ℝ)
    (hn : 0 ≤ n) (hp : 0 < p) (hr : 0 ≤ r) (hd : 0 ≤ d)
    (hs : n = r^2 + d^2) (hD : 5*n*d^2 ≤ 4*p)
    (hP : 8*r^2*d^2 ≤ p) (hC : |c| ≤ 3*r*d^2 + 5.59*d^3)
    (hk : 12/5 ≤ k) :
    0 < 3*(n-1)^2 + (8355109347883612/100000000000000000)*p +
      (14786264428575807/100000000000000000)*c +
      (9*k/(8*(36+k*n)))*c^2 := by
  have main := stable n p |c| r d _ hn hp (abs_nonneg c) hr hd hs hD hP hC (coupling n k hn hk)
  rw [sq_abs] at main
  linarith only [main, hp, abs_nonneg c, neg_le_abs c]
#print axioms benchmark
end Transfer
