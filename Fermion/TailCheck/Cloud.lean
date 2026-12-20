import Mathlib.Tactic
noncomputable section
/- Draft scalar transfer. q = sum of bottom five, j = smallest.
   Gaps use decimal literals as exact rationals. -/
namespace MaatisTail
set_option maxHeartbeats 1500000
def g (x t : ℝ) :=
  (-270*x^2 + 1038*x*t + 1032*x - 17*t^2 - 1124*t + 196)/806
def center (x t : ℝ) := (810*x - 3169*t + 64)/806

theorem certificate (x t u i w : ℝ)
    (erased : 3*(w-i) ≤ 4*(1-t)*u-u^2)
    (scaled : 4*w+6*i ≤
      7.5*(52/27)-18*(1-t)^2+33.75*t^2+7.5*(56/27-t^2)
      -3*((2.5*(x-2.5*t)-1.5*u)^2/4+
          (2.5*(4-t-(x-2.5*t))-1.5*(4*(1-t)-u))^2/5)) :
    w + 403/800*(u-center x t)^2 ≤ g x t := by
  unfold g center
  linarith only [scaled,erased]

theorem tail (x t : ℝ) (ht : 0 ≤ t) (ord : 6.5*t ≤ x)
    (hi : 1.36 ≤ g x t) : 1.2487 < x := by
  by_contra! h
  have up : t ≤ 12487/65000 := by linarith
  have f : 0 ≤ 1032+1038*t-270*(1.2487+x) := by linarith
  have b : 0 ≤ 1038*1.2487-1124-17*(12487/65000+t) := by linarith
  unfold g at hi
  linarith only [hi,mul_nonneg (sub_nonneg.mpr h) f,
    mul_nonneg (sub_nonneg.mpr up) b]
end MaatisTail

#print axioms MaatisTail.certificate
#print axioms MaatisTail.tail
