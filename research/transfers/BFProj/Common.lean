import Mathlib.Data.Real.Sqrt

namespace BFProj

def Common (q g : ℝ) : Prop :=
  ∃ z k β s t i j : ℝ, 0 ≤ z ∧ z ≤ 1/3 ∧ k = (Real.sqrt z+Real.sqrt (4-3*z))/2 ∧
  β = Real.sqrt (1-2*z) ∧ s^2+t^2 = 1 ∧ i^2 ≤ 1/2 ∧ i^2+j^2 ≤ 3/2 ∧
  q ≤ k*s^2+β*t^2 ∧ g^2 ≤ (i*s+j*t)^2

def Data (m v L : ℝ) : Prop :=
  ∃ a b c d U R h q g P Q X Y Z : ℝ,
  0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ 0 ≤ U ∧ 0 ≤ R ∧ 0 ≤ h ∧ h ≤ b ∧
  a+b+c+d+U+R=1 ∧ 4*a+3*b+2*c+d=L ∧ Common q g ∧
  P^2 ≤ 4*a*U ∧ Q^2 ≤ 4*d*h ∧ X^2 ≤ 4*(b-h)*U ∧ Y^2 ≤ 4*b*R ∧
  Z^2 ≤ 4*c*d*g^2 ∧ m ≤ P+Q+q*c ∧ v ≤ X+Y+Z

end BFProj
