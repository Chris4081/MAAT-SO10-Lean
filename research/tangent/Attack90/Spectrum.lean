import Spec91.Edge
namespace Spec90
open Spec91
def control (a b c d e f g h i j : ℝ) : Prop :=
  a+b+c+d+e+f+g+h+i+j=4 ∧
  a^2+b^2+c^2+d^2+e^2+f^2+g^2+h^2+i^2+j^2=56/27 ∧
  a ≤ 0.74163 ∧ b ≤ a ∧ c ≤ b ∧ d ≤ c ∧ e ≤ d ∧ f ≤ e ∧
  g ≤ f ∧ h ≤ g ∧ i ≤ h ∧ j ≤ i ∧ 0.08098 ≤ j ∧
  a+b+c < 2.06039 ∧ a+b+c+d+e < 2.952904 ∧
  0.35148 < h+j ∧ 0.37477 < h+1.14*j ∧ 0.39861 < h+1.3*j ∧
  0.43719 < h+1.6*j ∧ 0.46998 < h+1.9*j ∧ 0.48951 < h+2.1*j ∧
  1.15*a-0.61 < i+j ∧
  j≤0.255 ∧ h≤0.347 ∧ f≤0.4 ∧
  32/27 ≤ bound0 j h f ∧ 32/27 ≤ bound1 j h f ∧ 32/27 ≤ bound2 j h f ∧
  2.481 ≤ a+b+c+d ∧ a+b+c+d < 2.5745 ∧
  3.1 ≤ a+b+c+d+0.44*(a+b) ∧ a+b+c+d+0.44*(a+b) < 3.1835

theorem scalar_control :
    control (123/180) (123/180) (123/180) (91/180) (61/180)
      (57/180) (55/180) (55/180) (16/180) (16/180) := by
  norm_num [control,bound0,bound1,bound2]

#print axioms scalar_control
end Spec90
