import Mathlib.Tactic.Linarith
import Mathlib.Data.Real.Basic
noncomputable section
namespace DoubleStep
-- Unit contractions x,y in a common direction. z is the squared normalized
-- overlap. d2 is the Hilbert-Schmidt distance squared between the two
-- normalized one-body blocks. eps = beta/(a*b), eta = alpha/(a*b).
theorem coupled (x y z d2 eps eta da db : ℝ)
    (hx0 : 0 ≤ x) (hx : x ≤ 1) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hxy : z ≤ x*(1-y)) (hd : (x-y)^2 ≤ d2)
    (hb : eps = 1-z) (ha : 2*eta = da+db-1+d2) :
    da+db+eps^2/2 ≤ 2*(eta+eps) := by
  subst eps
  have E := sub_nonneg.mpr hxy
  have u := mul_nonneg (sub_nonneg.mpr hx) hy
  have p : 0 ≤ 1-z := by linarith [mul_nonneg hx0 hy]
  have a : (1-z)^2 ≤ (1-x+y)^2+2*(x*(1-y)-z) := by
    linarith only [mul_nonneg p u,mul_nonneg hz E,sq_nonneg ((1-z)-(1-x+y))]
  linarith only [a,ha,hd,E,sq_nonneg (1-x-y)]

theorem coupled9 (x y z d2 eps eta da db : ℝ)
    (hx0 : 0 ≤ x) (hx : x ≤ 1) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hxy : z ≤ x*(1-y)) (hd : (x-y)^2+(1-x+y)^2/8 ≤ d2)
    (hb : eps = 1-z) (ha : 2*eta = da+db-1+d2) :
    da+db+5/8*eps^2 ≤ 2*(eta+eps) := by
  subst eps
  have E := sub_nonneg.mpr hxy
  have u := mul_nonneg (sub_nonneg.mpr hx) hy
  have p : 0 ≤ 1-z := by linarith [mul_nonneg hx0 hy]
  have a : (1-z)^2 ≤ (1-x+y)^2+2*(x*(1-y)-z) := by
    linarith only [mul_nonneg p u,mul_nonneg hz E,sq_nonneg ((1-z)-(1-x+y))]
  linarith only [a,ha,hd,E,sq_nonneg (1-x-y)]

-- Orthogonal row, as for a natural splitting in dimension ten.
theorem natural9 (d2 eps eta da db : ℝ) (hd : 1/9 ≤ d2) (hb : eps = 1)
    (ha : 2*eta = da+db-1+d2) : da+db+10/9 ≤ 2*(eta+eps) := by
  linarith

#print axioms coupled
#print axioms coupled9
#print axioms natural9
end DoubleStep
