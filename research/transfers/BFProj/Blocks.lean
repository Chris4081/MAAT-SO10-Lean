import Mathlib.Data.Real.Basic
/- The same squared hole-axis strength z bounds the BF and CC terms. -/
namespace BFProj

def Blocks (m v L : ℝ) : Prop :=
  ∃ a b c d U R h z l n p q r s t : ℝ,
  0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ 0 ≤ U ∧ 0 ≤ R ∧
  a+b+c+d+U+R=1 ∧ L=4*a+3*b+2*c+d ∧
  0 ≤ h ∧ h ≤ (1-z)*b ∧ 0 ≤ z ∧ z ≤ 1/3 ∧ l^2=z ∧ n^2=4-3*z ∧
  0 ≤ l ∧ 0 ≤ n ∧
  p^2 ≤ 4*a*U ∧ q^2 ≤ 4*d*h ∧ r^2 ≤ 4*(b-h)*U ∧ s^2 ≤ 4*b*R ∧ t^2 ≤ 6*c*d ∧
  m ≤ p+q+((l+n)/2)*c ∧ v ≤ r+s+t

end BFProj
