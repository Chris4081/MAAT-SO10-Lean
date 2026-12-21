import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
noncomputable section
namespace Project
set_option maxHeartbeats 2600000

-- Magnitudes of the four paired coefficients of the contracted two-form
-- and of the corresponding four entries of a unit test form.
theorem gain_four (a b c d x y z w G : ℝ)
    (test : x^2+y^2+z^2+w^2 ≤ 1) (hg : 0 ≤ G)
    (bound : G ≤ (a*x+b*y+c*z+d*w)^2 - 2*((a*x)^2+(b*y)^2+(c*z)^2+(d*w)^2)) :
    6*G^2 ≤ 2*(a^2+b^2+c^2+d^2)^2-2*(a^4+b^4+c^4+d^4) := by
  let L : ℝ := a*b*x*y+a*c*x*z+a*d*x*w+b*c*y*z+b*d*y*w+c*d*z*w
  let A : ℝ := (a*b)^2+(a*c)^2+(a*d)^2+(b*c)^2+(b*d)^2+(c*d)^2
  let B : ℝ := (x*y)^2+(x*z)^2+(x*w)^2+(y*z)^2+(y*w)^2+(z*w)^2
  have h : 3*G ≤ 4*L := by
    unfold L
    linarith only [bound,sq_nonneg (a*x-b*y),sq_nonneg (a*x-c*z),sq_nonneg (a*x-d*w),
      sq_nonneg (b*y-c*z),sq_nonneg (b*y-d*w),sq_nonneg (c*z-d*w)]
  have u : 8*B ≤ 3 := by
    unfold B
    have r := mul_nonneg (sub_nonneg.mpr test)
      (show 0 ≤ 1+(x^2+y^2+z^2+w^2) by
        linarith [sq_nonneg x,sq_nonneg y,sq_nonneg z,sq_nonneg w])
    linarith only [r,sq_nonneg (x^2-y^2),sq_nonneg (x^2-z^2),sq_nonneg (x^2-w^2),
      sq_nonneg (y^2-z^2),sq_nonneg (y^2-w^2),sq_nonneg (z^2-w^2)]
  have v : L^2 ≤ A*B := by
    unfold L A B
    linarith only [
      sq_nonneg (a*b*x*z-a*c*x*y),
      sq_nonneg (a*b*x*w-a*d*x*y),
      sq_nonneg (a*b*y*z-b*c*x*y),
      sq_nonneg (a*b*y*w-b*d*x*y),
      sq_nonneg (a*b*z*w-c*d*x*y),
      sq_nonneg (a*c*x*w-a*d*x*z),
      sq_nonneg (a*c*y*z-b*c*x*z),
      sq_nonneg (a*c*y*w-b*d*x*z),
      sq_nonneg (a*c*z*w-c*d*x*z),
      sq_nonneg (a*d*y*z-b*c*x*w),
      sq_nonneg (a*d*y*w-b*d*x*w),
      sq_nonneg (a*d*z*w-c*d*x*w),
      sq_nonneg (b*c*y*w-b*d*y*z),
      sq_nonneg (b*c*z*w-c*d*y*z),
      sq_nonneg (b*d*z*w-c*d*y*w)]
  have an : 0 ≤ A := by
    unfold A
    linarith only [sq_nonneg (a*b),sq_nonneg (a*c),sq_nonneg (a*d),sq_nonneg (b*c),
      sq_nonneg (b*d),sq_nonneg (c*d)]
  have vl : 6*G^2 ≤ 4*A := by
    linarith only [v,mul_le_mul_of_nonneg_left u an,mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ 4*L+3*G by linarith)]
  unfold A at vl
  linarith only [vl]

theorem uniform_product (a b c d t G : ℝ) (ht : 0 ≤ t) (h : a^2+b^2+c^2+d^2 ≤ t)
    (g : 6*G^2 ≤ 2*(a^2+b^2+c^2+d^2)^2-2*(a^4+b^4+c^4+d^4)) : t+G ≤ 3/2*t := by
  have u : 0 ≤ a^2+b^2+c^2+d^2 := by
    linarith only [sq_nonneg a,sq_nonneg b,sq_nonneg c,sq_nonneg d]
  have z : 4*G^2 ≤ t^2 := by
    linarith only [g,mul_nonneg (sub_nonneg.mpr h) (add_nonneg ht u),
      sq_nonneg (a^2-b^2),sq_nonneg (a^2-c^2),sq_nonneg (a^2-d^2),
      sq_nonneg (b^2-c^2),sq_nonneg (b^2-d^2),sq_nonneg (c^2-d^2)]
  by_contra! hh
  linarith only [z,mul_pos (show 0 < 2*G-t by linarith) (show 0 < 2*G+t by linarith)]

-- P = t² + tr(T_B²). C is the centered scalar product of T_B and T_rest.
theorem smallest (W t R P C G : ℝ)
    (hw : 31/27 ≤ W) (ht : 0 ≤ t)
    (del : 2*R ≤ 52/27-8*t+6*t^2+2*(C+t*(4-t)/3)-P)
    (prod : W-R ≤ 4*(1-t)*(t+G)) (gain : 6*G^2 ≤ 4*t^2-P)
    (p0 : 2*t^2 ≤ P)
    (cs : 2*C ≤ (45/2)*(P-2*t^2)+(2/45)*(56/27-t^2-(4-t)^2/9)) :
    0.052 < t := by
  by_contra! no
  linarith only [hw,ht,no,del,prod,gain,p0,cs,
    sq_nonneg (G-4*(1-t)/135),mul_nonneg (sub_nonneg.mpr no) (show 0 ≤ 0.052+t by linarith)]

theorem highest (W t R P c G : ℝ) (hw : 4/3 ≤ W)
    (prod : W-R ≤ 4*(1-t)*(t+G)) (gain : 6*G^2 ≤ 4*t^2-P)
    (cs : 2*c ≤ P + 56/27 - 16*(1-t)^2/9)
    (scaled : 4*((1/2)*W+(1/2)*R) ≤ 3*(52/27-(1/2)*(8*t-2*c)+(1/4)*(4*t^2-P))) :
    t ≤ 0.681 := by
  by_contra! h
  linarith only [h,hw,prod,gain,cs,scaled,sq_nonneg (G-8*(1-t)/9),sq_nonneg (t-0.681)]

#print axioms gain_four
#print axioms uniform_product
#print axioms smallest
#print axioms highest
end Project
