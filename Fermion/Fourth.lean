import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
namespace Fourth

-- Two largest singular values of the symmetric exterior pairing against H.
theorem gap (s t : ℝ) (lo : 1.143 ≤ s) (hi : 3*s^2 ≤ 4)
    (hs : s^2+t^2 ≤ 2) : s ≤ 1.155 ∧ t ≤ 0.84 := by
  constructor
  · linarith [sq_nonneg (s-1.155)]
  · linarith [sq_nonneg (s-1.143),sq_nonneg (t-0.84)]

-- P is fraction of C perpendicular to the leading outer line.
theorem mass (s t P : ℝ) (p : 0 ≤ P) (r : P ≤ 1)
    (ord : t ≤ s)
    (hi : 3*s^2 ≤ 4) (hs : s^2+t^2 ≤ 2)
    (z : 1.143 ≤ s*(1-P)+t*P) : P ≤ 0.04 := by
  have lo : 1.143 ≤ s := by linarith [mul_nonneg (sub_nonneg.mpr ord) p]
  obtain ⟨a,b⟩ := gap s t lo hi hs
  linarith only [z,mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr r),
    mul_nonneg (sub_nonneg.mpr b) p]

-- g0,g1 are norms of the two projections of the normalized Riesz vector.
theorem coupling (P g0 g1 u v : ℝ) (p : P ≤ 0.04)
    (a : g0^2 ≤ 1) (b : g0^2+g1^2 ≤ 2)
    (c : u^2=1-P) (d : v^2=P) : u*g0+v*g1 ≤ 6/5 := by
  linarith only [p,a,b,c,d,sq_nonneg (u-g0),sq_nonneg (5*v-g1)]

-- w is the required projection of 2CF on Y3.
theorem impossible (w : ℝ) (upper : w^2 ≤ 4*(6/5)^2*(109/360)*(1/15)*(49/250))
    (req : w=49/250-129367/3069000) : False := by
  rw [req] at upper
  norm_num at upper

-- Reconstruct from the projected equations without using h.
theorem recover (A B E u y z w μ : ℝ)
    (mu : μ*(1364/3645)=56/27*(29/25)-(79529/20250)/2)
    (ha : A=2*(157/360)*(29/25+μ*(56/27-24/9)))
    (hb : B=2*(1/12)*(29/25+μ*(56/27-20/9)))
    (he : E=2*(1/9)*(29/25+μ*(56/27-8/9)))
    (e : E=A+u+2227/18000-(-4561/2046000))
    (b : B=y*11/12+u) (m : A+(y+z)*11/12=121/144)
    (w3 : w=49/250-u) :
    z=5843599/16879500 ∧ 1.143*(109/360) ≤ z ∧ w=49/250-129367/3069000 := by
  refine ⟨?_,?_,?_⟩ <;> linarith
#print axioms gap
#print axioms mass
#print axioms coupling
#print axioms impossible
#print axioms recover
end Fourth

namespace Fourth
theorem no_fourth (s t P g0 g1 u v z w : ℝ)
    (hz : z=5843599/16879500) (hw : w=49/250-129367/3069000)
    (p : 0 ≤ P) (r : P ≤ 1) (ord : t ≤ s)
    (hi : 3*s^2 ≤ 4) (hs : s^2+t^2 ≤ 2)
    (pair : z ≤ (109/360)*(s*(1-P)+t*P))
    (a : g0^2 ≤ 1) (b : g0^2+g1^2 ≤ 2)
    (c : u^2=1-P) (d : v^2=P)
    (ng : 0 ≤ u*g0+v*g1)
    (bound : w^2 ≤ 4*(u*g0+v*g1)^2*(109/360)*(1/15)*(49/250)) : False := by
  have pm := mass s t P p r ord hi hs (by linarith only [pair,hz])
  have cc := coupling P g0 g1 u v pm a b c d
  apply impossible w _ hw
  linarith only [bound,mul_nonneg (sub_nonneg.mpr cc) (show 0 ≤ 6/5+(u*g0+v*g1) by linarith only [ng])]
#print axioms no_fourth
end Fourth
