import Spec91.Edge
import BFProj.Common

/-! A negative control. The displayed scalar system allows equality at 91.
The variables do not purport to be realized by any common vector. -/
noncomputable section
namespace Attack91
set_option maxHeartbeats 4200000
open Spec91

def cuts (a b c d e f g h i j : ℝ) : Prop :=
  a+b+c+d+e+f+g+h+i+j=4 ∧
  a^2+b^2+c^2+d^2+e^2+f^2+g^2+h^2+i^2+j^2=56/27 ∧
  a ≤ 0.72897 ∧ b ≤ a ∧ c ≤ b ∧ d ≤ c ∧ e ≤ d ∧ f ≤ e ∧
  g ≤ f ∧ h ≤ g ∧ i ≤ h ∧ j ≤ i ∧ 0.09889 ≤ j ∧
  a+b+c < 2.0295 ∧ a+b+c+d+e < 2.923051 ∧
  0.3659 < h+j ∧ 0.39024 < h+1.14*j ∧ 0.41532 < h+1.3*j ∧
  0.45638 < h+1.6*j ∧ 0.4918 < h+1.9*j ∧ 0.51314 < h+2.1*j ∧
  0.73463 < f+1.2*h+1.6*j ∧
  11/9 ≤ bound0 j h f ∧ 11/9 ≤ bound1 j h f ∧ 11/9 ≤ bound2 j h f

theorem spectrum_test :
    cuts (72/99) (72/99) (56/99) (55/99) (33/99) (30/99) (28/99) (28/99) (11/99) (11/99) := by
  norm_num [cuts,bound0,bound1,bound2]

theorem common_test : BFProj.Common 1.154 0 := by
  refine ⟨1/3,_,_,1,0,0,0,by norm_num,le_rfl,rfl,rfl,?_,?_,?_,?_,?_⟩
  all_goals norm_num
  have b : 0.577 ≤ Real.sqrt (1/3) := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/3)]
    norm_num
  have d : 1.732 ≤ Real.sqrt 3 := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    norm_num
  norm_num at b
  linarith only [b,d]

def separate (W L : ℝ) : Prop :=
  ∃ m v y : ℝ, 0 ≤ m ∧ 0 ≤ v ∧ 0 ≤ y ∧
    BFProj.Data m v L ∧ W=m^2+v^2+y^2 ∧ v^2+2*y^2 ≤ (4-L)^2/4 ∧
    6*(v^2+2*m^2) ≤ (2+L)^2 ∧ 12*m^2 ≤ (6-L)^2

theorem projection_test : separate (11/9) (255/99) := by
  refine ⟨0.987,0,Real.sqrt (11/9-0.987^2),by norm_num,le_rfl,Real.sqrt_nonneg _,?_,?_⟩
  · refine ⟨19/44,0,14/33,0,19/132,0,0,1.154,0,0.4986,0,0,0,0,?_⟩
    norm_num
    convert common_test using 1
    norm_num
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 11/9-0.987^2)]
  norm_num

theorem failed_shortcut :
    ¬ (∀ a b c d e f g h i j : ℝ, cuts a b c d e f g h i j →
       2.552 ≤ a+b+c+d → a+b+c+d ≤ 2.586 →
       3.484 ≤ a+b+c+d + 0.65*(a+b) →
       ∀ W, separate W (a+b+c+d) → W < 11/9) := by
  intro candidate
  have m := candidate _ _ _ _ _ _ _ _ _ _ spectrum_test (by norm_num) (by norm_num)
    (by norm_num) (11/9) (by convert projection_test using 1;norm_num)
  exact lt_irrefl _ m
end Attack91
#print axioms Attack91.spectrum_test
#print axioms Attack91.common_test
#print axioms Attack91.projection_test
#print axioms Attack91.failed_shortcut
