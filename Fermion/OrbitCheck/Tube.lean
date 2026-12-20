import Mathlib.Tactic
/- Scalar certificate. Spectral inputs are checked independently by tube.py.
   The path from a complex four-form to these inequalities is analytic. -/
namespace MAAT.Orbit
set_option maxHeartbeats 1500000

/-- r = tan(angle), b = |R|/r, s = |normal component|/r².
    J bounds the absolute mixed trace divided by r³. -/
theorem tube {r b s J f : ℝ} (hr : 0 < r) (cap : r ≤ 1/12)
    (hs : 0 ≤ s)
    (base : b^2 ≤ 100/27)
    (refined : b^2 ≤ 8/3 + 28/27*(s*r)^2)
    (cs : J ≤ 1.55*b)
    (constraint : 2.64*s ≤ max (64/27) (32/27+b^2) + 2*J*r + 2*r^2)
    (energy : f ≤ -16 + 26.4*(s*r)^2 + 38.4*s*r +
                    (64.8+18*J)*r+23.2*r^2) :
    f < -0.75 := by
  have rr := pow_le_pow_left₀ hr.le cap 2
  have jcap : J ≤ 3.1 := by linarith only [base,cs,sq_nonneg (b-2)]
  have scale := mul_le_mul jcap cap hr.le (by norm_num)
  have m : max (64/27) (32/27+b^2) ≤ (132:ℝ)/27 :=
    max_le (by norm_num) (by linarith only [base])
  have s1 : s ≤ 2.1 := by linarith only [constraint,m,scale,rr]
  have v := pow_le_pow_left₀ (mul_nonneg hs hr.le) (mul_le_mul s1 cap hr.le (by norm_num)) 2
  have b2 : b^2 ≤ 2.7 := by linarith only [refined,v]
  have j2 : J ≤ 2.56 := by linarith only [b2,cs,sq_nonneg (b-1.65)]
  have t := mul_le_mul j2 cap hr.le (by norm_num)
  have m2 : max (64/27) (32/27+b^2) ≤ (32:ℝ)/27+2.7 :=
    max_le (by norm_num) (by linarith only [b2])
  have s2 : s ≤ 5/3 := by linarith only [constraint,m2,t,rr]
  have sr := mul_le_mul s2 cap hr.le (by norm_num)
  have sr2 := pow_le_pow_left₀ (mul_nonneg hs hr.le) sr 2
  linarith only [energy,sr,sr2,cap,t,rr]
end MAAT.Orbit
#print axioms MAAT.Orbit.tube
