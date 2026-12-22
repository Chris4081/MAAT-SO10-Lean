import Global
import Mathlib.Tactic
noncomputable section
namespace SharedJ
open SharedR
set_option maxHeartbeats 5800000
def Axes (W L : ℝ) : Prop :=
  ∃ a b c d e f g h i j P : ℝ,
  b ≤ a ∧ c ≤ b ∧ d ≤ c ∧ e ≤ d ∧ f ≤ e ∧ g ≤ f ∧ h ≤ g ∧ i ≤ h ∧ j ≤ i ∧
  a+b+c+d=L ∧ a+b+c+d+e+f+g+h+i+j=4 ∧
  a^2+b^2+c^2+d^2+e^2+f^2+g^2+h^2+i^2+j^2=56/27 ∧
  High W a ∧ Low W j ∧
  (∃ R : ℝ, W-R ≤ 6*j*(1-j) ∧ SharedCap.First W j h R ∧
    SharedCap.Second W j h R ∧ SharedCap.Nested W j h f R) ∧
  Top3 W (a+b+c) P ∧ Delete3 a b c P

theorem deletion (r : ℝ) (hi : r ≤ 0.017) :
    Delete3 0.726 0.726 (0.534+r) 0.329 := by
  refine ⟨0.071,0,0,0.071,0,0.187,by norm_num,?_⟩
  intro u v w norm
  unfold gram3
  linarith only [sq_nonneg ((1-(0.726*u^2+0.726*v^2+(0.534+r)*w^2))-1/3),
    norm,sq_nonneg u,sq_nonneg v,sq_nonneg w,mul_le_mul_of_nonneg_right hi (sq_nonneg w)]

theorem axes : Axes 1.22380941 2.52 := by
  let r := Real.sqrt (7291/27000000)
  have sq : r^2=7291/27000000 := Real.sq_sqrt (by norm_num)
  have pos : 0 ≤ r := Real.sqrt_nonneg _
  have lo : 0.016 ≤ r := by nlinarith
  have hi : r ≤ 0.017 := by nlinarith
  refine ⟨0.726,0.726,0.534+r,0.534-r,0.505,0.251,0.181,0.181,0.181,0.181,0.329,
    le_rfl,by linarith,by linarith,by linarith,by norm_num,by norm_num,
    le_rfl,le_rfl,le_rfl,by ring,by ring,by linarith only [sq],?_,?_,?_,?_,deletion r hi⟩
  · exact ⟨0.074,1.478,1.709,0.324,by norm_num⟩
  · exact ⟨0.345,0.2,0.09,by norm_num⟩
  · refine ⟨0.345,by norm_num,?_,?_,?_⟩
    · refine ⟨0.181,0.13,le_rfl,by norm_num,?_⟩
      unfold Base
      refine ⟨1.273,by norm_num⟩
    · refine ⟨0.181,0.138,le_rfl,by norm_num,?_⟩
      unfold Base
      refine ⟨2.101,by norm_num⟩
    · refine ⟨0.181,0.251,0.13,le_rfl,le_rfl,by norm_num,by norm_num,by norm_num,
        0.36,0.93,by norm_num,?_⟩
      unfold Base
      refine ⟨1.077,by norm_num⟩
  · refine ⟨0.424,0.29,0.134+r,0.152-r,0.477,0.478,?_⟩
    refine ⟨by norm_num,by norm_num,by linarith,by linarith,by ring,by ring,
      by norm_num,by norm_num,by linarith,by linarith,by norm_num⟩
#print axioms deletion
#print axioms axes
end SharedJ
