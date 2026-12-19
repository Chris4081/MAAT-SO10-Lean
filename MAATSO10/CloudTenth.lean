import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace Tenth
set_option maxHeartbeats 1500000

-- R = r², A = r e ∧ Z₀, Y = X ∧ X, b = ⟨Y,A⟩.
-- D and W are evaluated at X, Dt and Wt at X_t = t r e + Z.
theorem defect (t R q s0 s1 D W b Dt Wt : ℝ)
    (hd : Dt = D-(1-t^2)*R*(4*q+4*s0+2*s1))
    (hw : Wt = W-4*(1-t)*b+4*(1-t)^2*R*s0) :
    3*((7-t)*(D-4*(1-t^2)*R*q)-4*(1+t)*W) =
    (7-t)*(3*Dt-4*Wt) +
    (1-t)*(16*W-16*(7-t)*b+4*(7-t)^2*R*s0) +
    6*(7-t)*(1-t^2)*R*s1 := by
  rw [hd,hw]
  ring

-- The second nonnegative term is a Gram square. Cauchy suffices.
theorem gram (t R s0 W b : ℝ) (hw : 0 ≤ W) (ha : 0 ≤ R*s0)
    (cs : b^2 ≤ W*(R*s0)) :
    0 ≤ 16*W-16*(7-t)*b+4*(7-t)^2*R*s0 := by
  rcases hw.eq_or_lt with h|h
  · have hb : b = 0 := by rw [← h] at cs; nlinarith
    rw [hb,← h]
    linarith only [mul_nonneg (sq_nonneg (7-t)) ha]
  · apply nonneg_of_mul_nonneg_right _ h
    linarith only [sq_nonneg (4*W-2*(7-t)*b),
      mul_nonneg (sq_nonneg (7-t)) (sub_nonneg.mpr cs)]

theorem family (t R q s0 s1 D W b Dt Wt : ℝ)
    (lo : -1 ≤ t) (hi : t ≤ 1) (hr : 0 ≤ R) (hs : 0 ≤ s1)
    (hd : Dt = D-(1-t^2)*R*(4*q+4*s0+2*s1))
    (hw : Wt = W-4*(1-t)*b+4*(1-t)^2*R*s0)
    (sharp : 4*Wt ≤ 3*Dt)
    (sq : 0 ≤ 16*W-16*(7-t)*b+4*(7-t)^2*R*s0) :
    4*(1+t)*W ≤ (7-t)*(D-4*(1-t^2)*R*q) := by
  have a : 0 ≤ 7-t := by linarith
  have c : 0 ≤ 1-t^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr lo)]
  have l := mul_nonneg a (sub_nonneg.mpr sharp)
  have m := mul_nonneg (sub_nonneg.mpr hi) sq
  have n := mul_nonneg (mul_nonneg (mul_nonneg a c) hr) hs
  linarith only [defect t R q s0 s1 D W b Dt Wt hd hw,l,m,n]

-- Half-scale corollary with an explicit square G = ‖4Y - 13A‖².
theorem half (R q s0 s1 D W b Dh Wh : ℝ)
    (hr : 0 ≤ R) (hs : 0 ≤ s1)
    (hd : Dh = D-3/4*R*(4*q+4*s0+2*s1))
    (hw : Wh = W-2*b+R*s0)
    (sharp : 4*Wh ≤ 3*Dh)
    (sq : 0 ≤ 16*W-104*b+169*R*s0) :
    12*W ≤ 13*(D-3*R*q) := by
  linarith only [hd,hw,sharp,sq,mul_nonneg hr hs]

theorem challenge (D W P R q : ℝ) (hd : D = 19/12) (hr : R = (14/25)^2)
    (hq : q = 1-R) (hp : P = 2*D-W) (cut : 12*W ≤ 13*(D-3*R*q)) :
    W ≤ 57133063/56250000 ∧ W < 7/6 ∧
    120991937/56250000 ≤ P ∧ 2 < P ∧
    0.00399042 < 0.08355109347883612*P-0.14786264428575807*2+0.03*2^2 := by
  rw [hq,hr,hd] at cut
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

end Tenth
