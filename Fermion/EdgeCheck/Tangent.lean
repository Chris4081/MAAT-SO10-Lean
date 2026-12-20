import EdgeCheck.Window
import Edge
noncomputable section
namespace MAAT.Fock.Cap.AB
open MAAT.Cone MAAT.Heavy MAAT.Fock.Tail MAAT.Fock.Cut MAAT.Fock.Rigidity MAAT.Fermion
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

lemma yzEdge {a b c d e U R h x y z r δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hu : 0 ≤ U) (hr : 0 ≤ R) (H : 0 ≤ h)
    (tot : a+b+c+d+e=1) (occ : 4*a+3*b+2*c+d=8/3-δ) (E : U+R=e)
    (lo : 0 ≤ δ) (rd : 3.33 ≤ r) (ru : r ≤ 10/3)
    (s : x+y+z=r) (xx : x^2 ≤ 48*a*U) (yy : y^2 ≤ 48*d*h) (zz : z^2 ≤ 16*c^2) :
    r^2/12 ≤ 25/27+0.556*δ-1.665*b-2.775*d+1.921*h+1.929*d-3.33*R-0.555*(4*c-z) := by
  have x0 : x ≤ 2*a+6*U := by
    by_contra! h
    linarith only [xx,mul_pos (sub_pos.mpr h) (show 0<x+(2*a+6*U) by linarith only [ha,hu,h]),
      sq_nonneg (2*a-6*U)]
  have z0 : z ≤ 4*c := by
    by_contra! h
    linarith only [zz,mul_pos (sub_pos.mpr h) (show 0<z+4*c by linarith only [hc,h])]
  have t : r-10/3 ≤ δ-3*b-5*d+y-6*R-(4*c-z) := by
    linarith only [tot,occ,E,s,x0]
  have u := mul_le_mul_of_nonneg_right t (show 0 ≤ r+10/3 by linarith only [rd])
  have y0 : y*(r+10/3)/12 ≤ 1.921*h+1.929*d := by
    have k : 5/9*|y| ≤ 1.921*h+1.929*d := by
      by_contra! q
      have g := mul_pos (sub_pos.mpr q)
        (show 0<5/9*|y|+(1.921*h+1.929*d) by linarith only [q,hd,H])
      have a := sq_abs y
      linarith only [a,g,yy,sq_nonneg (1.921*h-1.929*d),mul_nonneg hd H]
    linarith only [k,mul_le_mul_of_nonneg_right (le_abs_self y)
      (show 0 ≤ r+10/3 by linarith only [rd]),mul_le_mul_of_nonneg_right ru (abs_nonneg y)]
  have v : 0 ≤ 3*b+5*d+6*R+(4*c-z) := by linarith only [hb,hd,hr,z0]
  linarith only [u,y0,mul_le_mul_of_nonneg_right rd v,
    mul_le_mul_of_nonneg_right ru lo,lo,hb,hd,hr,z0]

lemma partYoung {x a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : x^2 ≤ a*b)
    (k : ℝ) (hk : 0 < k) : 2*x ≤ k*a+b/k := by
  rw [← sub_le_iff_le_add',le_div_iff₀ hk]
  by_contra! t
  rcases ha.eq_or_lt with q|q
  · rw [← q] at h t
    have e : x=0 := sq_eq_zero_iff.mp (by linarith only [h,sq_nonneg x])
    rw [e] at t
    linarith only [t,hb]
  linarith only [mul_lt_mul_of_pos_left t q,h,sq_nonneg (k*a-x)]

end MAAT.Fock.Cap.AB
