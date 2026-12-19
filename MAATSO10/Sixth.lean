import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
namespace Sixth
set_option maxHeartbeats 4500000
-- H counts external indices. x,w are squared norms with zero, one outside.
theorem shadow (n R p D H x w : ℝ) (hn : 0 ≤ n) (hx : 0 ≤ x)
    (hw : w + 4*x ≤ 4*R) (hh : 2*(n-x)-w ≤ H)
    (hD : n*H ≤ D) (hp : 5*D ≤ 4*p) :
    5*n*(2*n-4*R) ≤ 4*p := by
  have h : 2*n-4*R ≤ H := by linarith
  linarith only [mul_le_mul_of_nonneg_left h hn,hD,hp]

theorem coarse (n p c K : ℝ) (hn : 0 ≤ n)
    (hK : 9 ≤ 8*(240/11+n)*K)
    (e : 3*(n-1)^2+0.0835*p-0.148*c+K*c^2 ≤ 0) :
    3*(n-1)^2+0.0835*p ≤ 0.10621+0.00487*n := by
  have h : 3*(n-1)^2 + 0.0835*p ≤ 0.148^2*2*(240/11+n)/9 := by
    have m : 0 < 8*(240/11+n) := by linarith
    apply le_of_mul_le_mul_left _ m
    linarith only [mul_le_mul_of_nonneg_left e m.le,
      mul_le_mul_of_nonneg_right hK (sq_nonneg c),
      sq_nonneg (3*c - 4*0.148*(240/11+n)/3)]
  linarith

theorem radius (n p R : ℝ) (hn : 0 ≤ n)
    (h6 : 5*n*(2*n-4*R) ≤ 4*p) (hP : 8*R*(n-R) ≤ p)
    (e : 3*(n-1)^2+0.0835*p ≤ 0.10621+0.00487*n) :
    0.7225 < R := by
  have low : p < 1.38*n^2 := by
    by_contra ht
    linarith only [e,le_of_not_gt ht, sq_nonneg (n-6.00487/(2*(3+0.0835*1.38)))]
  have l : 0.223*n < R := by
    by_contra ht
    linarith only [low,h6,mul_le_mul_of_nonneg_left (le_of_not_gt ht) hn,sq_nonneg n]
  by_contra ht
  have h := sub_nonneg.mpr (le_of_not_gt ht)
  by_cases hc : n ≤ 0.7225 + 0.223*n
  · linarith only [hP,mul_nonneg h (sub_nonneg.mpr hc),mul_nonneg h (sub_pos.mpr l).le,
      e,sq_nonneg (n-(6.00487-0.0835*8*0.7225)/6)]
  · have hc' : 0 ≤ n - (0.7225 + 0.223*n) := by linarith
    linarith only [low,hP,mul_nonneg (sub_pos.mpr l).le hc',mul_nonneg h (sub_pos.mpr l).le,sq_nonneg n]

theorem poly (u : ℝ) (hu : 0 ≤ u) :
    0 < 0.18848 - 0.148*u + 0.0835*7/85*u^2 +
      (0.032*u^2)*(0.048*(2.55+u)^2-0.3075) := by
  linarith only [sq_nonneg (u-1.866),mul_nonneg hu (sq_nonneg (u-1.866)),
    sq_nonneg (u^2-1.866^2),sq_nonneg (u-2),sq_nonneg (u-1.8)]

theorem near (r d u : ℝ) (hr : 0.85 ≤ r) (hu : 0 ≤ u) (hd : u^2 ≤ 31.25*d^2) :
    0 < 0.3*(1-r^2-d^2)-0.0075*d^2 + 0.0835*(8*r^2+7/85*u^2)
      -0.148*(3*r+u)+0.048*d^2*(3*r+u)^2 := by
  have h1 : 0.18848 ≤ 0.368*r^2-0.444*r+0.3 := by
    linarith only [hr,sq_nonneg (r-0.85)]
  have h2 : (2.55+u)^2 ≤ (3*r+u)^2 := by
    nlinarith only [hr,hu,mul_nonneg (show 0 ≤ r-0.85 by linarith) hu,sq_nonneg (r-0.85)]
  have h3 : 0 ≤ 0.048*(2.55+u)^2-0.3075 := by nlinarith only [hu,sq_nonneg u]
  linarith only [poly u hu,h1,mul_le_mul_of_nonneg_left h2 (sq_nonneg d),
    mul_le_mul_of_nonneg_right hd h3]

theorem positive (n p c r d K : ℝ)
    (hn : 0 ≤ n) (hp : 0 < p) (hr : 0 ≤ r) (hd : 0 ≤ d)
    (hs : n = r^2 + d^2)
    (h6 : 5*n*(2*n-4*r^2) ≤ 4*p)
    (hP : 8*r^2*d^2 ≤ p)
    (hC : c ≤ 3*r*d^2 + 5.59*d^3)
    (h5 : 7*(max 0 (c-3*r*d^2))^2 ≤ 85*d^2*(p-8*r^2*d^2))
    (hK : 9 ≤ 8*(240/11+n)*K) :
    0 < 3*(n-1)^2+0.0835*p-0.148*c+K*c^2 := by
  by_contra ht
  have E := le_of_not_gt ht
  have he := coarse n p c K hn hK E
  have n2 : n ≤ 1.2 := by
    by_contra h
    linarith only [he,hp,lt_of_not_ge h,sq_nonneg (n-1.2)]
  have km : 0.048 ≤ K := by
    by_contra h
    linarith only [n2,hK,mul_le_mul_of_nonneg_left (le_of_not_ge h)
      (show 0 ≤ 8*(240/11+n) by linarith only [hn])]
  have hR := radius n p (r^2) hn h6 (by rw [show n-r^2=d^2 by linarith];exact hP) he
  have r8 : 0.85 ≤ r := by
    by_contra h
    linarith only [hR,mul_le_mul_of_nonneg_right (le_of_not_ge h) hr,le_of_not_ge h]
  have bd := mul_le_mul_of_nonneg_right km (sq_nonneg c)
  by_cases small : c ≤ 3*r*d^2
  · have hh : 3*r ≤ 0.45*8*r^2 := by
      linarith only [r8,sq_nonneg (r-0.85)]
    linarith only [small,mul_le_mul_of_nonneg_right hh (sq_nonneg d),hP,hp,bd,
       sq_nonneg (n-1),sq_nonneg c,E]
  have hpos : 0 < c-3*r*d^2 := by linarith only [lt_of_not_ge small]
  have dp : 0 < d := by
    rcases hd.eq_or_lt with h|h
    · subst d
      linarith only [hC,hpos]
    · exact h
  have dd := sq_pos_of_pos dp
  let u := (c-3*r*d^2)/d^2
  have hu : 0 ≤ u := (div_pos hpos dd).le
  have uc : u*d^2=c-3*r*d^2 := div_mul_cancel₀ _ dd.ne'
  have uu : u ≤ 5.59*d := by
    apply le_of_mul_le_mul_right _ dd
    linarith only [uc,hC]
  have du : u^2 ≤ 31.25*d^2 := by
    linarith only [mul_le_mul_of_nonneg_left uu hu,mul_le_mul_of_nonneg_right uu hd,dd]
  rw [max_eq_right hpos.le,← uc] at h5
  have pp : (8*r^2+7/85*u^2)*d^2 ≤ p := by
    apply le_of_mul_le_mul_right _ dd
    linarith only [h5]
  have eq : (3*r+u)*d^2=c := by linarith only [uc]
  have sq : ((3*r+u)*d^2)^2=c^2 := by rw [eq]
  rw [hs] at E
  linarith only [E,pp,eq,sq,bd,mul_pos (near r d u r8 hu du) dd,
    sq_nonneg (r^2+d^2-1+0.05*d^2)]

theorem benchmark (n p c r d k : ℝ)
    (hn : 0 ≤ n) (hp : 0 < p) (hr : 0 ≤ r) (hd : 0 ≤ d)
    (hs : n = r^2 + d^2)
    (h6 : 5*n*(2*n-4*r^2) ≤ 4*p)
    (hP : 8*r^2*d^2 ≤ p)
    (hC : |c| ≤ 3*r*d^2 + 5.59*d^3)
    (h5 : 7*(max 0 (|c|-3*r*d^2))^2 ≤ 85*d^2*(p-8*r^2*d^2))
    (hk : 33/20 ≤ k) :
    0 < 3*(n-1)^2 + (8355109347883612/100000000000000000)*p +
      (14786264428575807/100000000000000000)*c +
      (9*k/(8*(36+k*n)))*c^2 := by
  have kn := mul_nonneg (show 0 ≤ k by linarith only [hk]) hn
  have hK : 9 ≤ 8*(240/11+n)*(9*k/(8*(36+k*n))) := by
    rw [← mul_div_assoc, le_div_iff₀ (by linarith only [kn])]
    linarith only [hk]
  have h := positive n p |c| r d _ hn hp hr hd hs h6 hP hC h5 hK
  rw [sq_abs] at h
  linarith only [h,hp,abs_nonneg c,neg_le_abs c]
end Sixth
