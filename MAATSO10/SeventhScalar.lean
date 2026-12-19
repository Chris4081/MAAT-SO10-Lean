import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
namespace Seventh
set_option maxHeartbeats 2500000
-- A,B,F stand for J5940,J2100,J45. u2 = squared norm of U(Z).
theorem ubound (A B F u2 p D W : ℝ)
    (hA : 0 ≤ A) (hj : p = 10*A+18*B+10*F)
    (hu : u2 = -15/4*A+45/4*B+75*F)
    (hw : 70*F=W) (hp : p=2*D-W) (hs : 4*W ≤ 3*D) :
    56*u2 ≤ 85*D := by
  linarith

-- z signed. Orient X so C is nonnegative. q = d². C = C(X).
theorem seventh (p C r q D z u2 CZ W WX DX s0 s1 s2 : ℝ)
    (hq : 0 < q) (h1 : 0 ≤ s1)
    (hs : q=s0+s1+s2) (hz : z ≤ s2)
    (hD : DX=D+r^2*(8*s0+6*s1+4*s2))
    (hW : 4*W ≤ 3*D)
    (hy : WX ≤ (7/3)*(4*r^2*s0)+(7/4)*W)
    (hp : p = 2*DX-WX)
    (hu : 56*u2 ≤ 85*D)
    (hc : C=CZ+3*r*z)
    (hb : CZ^2+q*z^2 ≤ 4*q*u2) :
    680*q*(p-20/3*r^2*q-4/3*r^2*z) ≥ 77*((C-3*r*z)^2+q*z^2) := by
  have t : 11/16*D ≤ p-20/3*r^2*q-4/3*r^2*z := by
    linarith only [hD,hW,hy,hp,mul_le_mul_of_nonneg_left hz (sq_nonneg r),
      congrArg (fun x : ℝ => r^2*x) hs, mul_nonneg (sq_nonneg r) h1]
  rw [show C-3*r*z=CZ by linarith only [hc]]
  linarith only [hb,mul_le_mul_of_nonneg_left hu hq.le,
    mul_le_mul_of_nonneg_left t hq.le]

theorem exclude (z : ℝ) (h :
    680*(16/25 : ℝ)*(2-20/3*(3/5)^2*(16/25)-4/3*(3/5)^2*z) ≥
      77*((2-3*(3/5)*z)^2+(16/25)*z^2)) : False := by
  linarith only [h,sq_nonneg (z-21594/37345)]

-- A remaining scalar obstruction: r = 9/20, d² = 319/400, n = 1.
-- Use the stronger cubic cap with d³ replaced by 0.8*d² (d > 0.8).
namespace Remaining
noncomputable section
def r : ℝ := 9/20
def q : ℝ := 319/400
def p : ℝ := 17/10
def c : ℝ := 2
def z : ℝ := 3/4
theorem obstruction :
    r^2+q = 1 ∧ 5*q ≤ 4*p ∧ 8*r^2*q ≤ p ∧ (0.8:ℝ)^2 ≤ q ∧
    c ≤ 3*r*q+5.59*0.8*q ∧ 0 ≤ c-3*r*q ∧
    7*(c-3*r*q)^2 ≤ 85*q*(p-8*r^2*q) ∧
    5*(2-4*r^2) ≤ 4*p ∧ 0 ≤ z ∧ z ≤ q ∧
    680*q*(p-20/3*r^2*q-4/3*r^2*z) ≥ 77*((c-3*r*z)^2+q*z^2) ∧
    p+0.30*c^2 < 1.77*c ∧
    0.08355109347883612*p-0.14786264428575807*c+0.03*c^2 < 0 := by
  norm_num [r,q,p,c,z]
end
end Remaining
end Seventh
