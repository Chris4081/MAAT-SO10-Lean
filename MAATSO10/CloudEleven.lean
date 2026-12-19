import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Eleventh
set_option maxHeartbeats 1500000

-- m1,m2,m3 are the squared masses of X∧X with 1,2,3 tail indices.
theorem overlap (W m1 m2 m3 L : ℝ)
    (mass : W=m1+m2+m3) (count : L=7*m1+6*m2+5*m3)
    (pos : 0 ≤ m3) : L-6*W ≤ m1 := by linarith

-- a,b,c,d are the squared masses of X with 0,1,2,3 tail indices.
theorem first (a b c d N H : ℝ)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (total : N=a+b+c+d) (tail : H=b+2*c+3*d)
    (small : 2*H ≤ N) : 4*a*b ≤ 4*(N-H)*H := by
  have x : 0 ≤ H-b := by linarith
  have y : 0 ≤ N-H-b := by linarith
  nlinarith only [mul_nonneg x y,
    congrArg (fun z : ℝ => z*b) total, mul_nonneg (show 0 ≤ c+d by linarith)
      hb]

-- In dimension 10, tr(T_U)=4u and 10 tr(T_U²) ≥ 16u².
theorem rest (u D W : ℝ) (traceBound : 5*D ≤ 12*u^2)
    (sharp : 4*W ≤ 3*D) : 5*W ≤ 9*u^2 := by linarith

-- A = head-only part, U = X-A. B2,B3 = ‖A∧X₂‖², ‖A∧X₃‖².
-- young is the squared norm estimate on 2A∧(X₂+X₃)+U∧U.
theorem tailBound (a b c d N H W m1 B2 B3 WU : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (total : N=a+b+c+d) (tail : H=b+2*c+3*d)
    (one : m1 ≤ 4*a*b) (two : B2 ≤ a*c) (three : B3 ≤ a*d)
    (young : W-m1 ≤ 8*(B2+B3)+2*WU)
    (restBound : 5*WU ≤ 9*(b+c+d)^2) :
    W ≤ 4*N*H - 2/5*H^2 := by
  have h : 0 ≤ (H-(b+c+d))*(9*(b+c+d)-H) :=
    mul_nonneg (by linarith) (by linarith)
  rw [total,tail]
  rw [tail] at h
  linarith only [h,one,two,three,young,restBound,mul_nonneg ha hd]

theorem jointTest (W L m1 : ℝ) (w : W=71/100) (l : L=7*(709/1000))
    (lower : L-6*W ≤ m1)
    (upper : m1 ≤ 4*(1-3*(42/1000))*(3*(42/1000))) : False := by
  linarith

theorem spectrumTest (W H : ℝ) (h : H=3*(42/1000))
    (bound : W ≤ 4*1*H - 2/5*H^2) :
    W ≤ 622062/1250000 ∧ W < 71/100 := by
  rw [h] at bound
  constructor <;> linarith

end Eleventh
