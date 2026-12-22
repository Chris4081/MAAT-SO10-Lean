import SpectrumWitness
import SameTest
import Diagonal
noncomputable section
namespace SharedJ
open PositiveCap
set_option maxHeartbeats 9600000

theorem mono (z z' k k' s : ℝ) (h : Family z k s)
    (lo : z' ≤ z) (hi : k ≤ k') (sc : s ≤ 1) : Family z' k' s := by
  intro p hp le
  have w : 0 ≤ 1+p-p*s := by linarith only [mul_le_mul_of_nonneg_left sc hp]
  linarith only [h p hp le,mul_le_mul_of_nonneg_left lo (show 0 ≤ 1+p by linarith),
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr le)) w]

-- Keep X=.062, Y=.067, v=.568. The original Cloud interpolation admits Z=.44, g=1.18.
theorem freed : (0.44:ℝ)^2 ≤ 4*0.25*0.14*1.18^2 ∧
    (0.568:ℝ) ≤ 0.062+0.067+0.44 ∧
    Family (1.18^2) (3/2-0.0989^2/(8*0.14^2)) (0.10555^2/(0.25*0.0875)) := by
  refine ⟨by norm_num,by norm_num,?_⟩
  apply mono (1.18^2) _ 1.425 _ _ _ le_rfl (by norm_num) (by norm_num)
  intro p hp h1
  norm_num
  linarith only [sq_nonneg (p-0.21),hp,h1]

def Chan (W L : ℝ) : Prop :=
  ∃ a b c d U R h q g P Q X Y Z m v y f r ce Λ ρ K : ℝ,
  0 ≤ a ∧ 0 ≤ b ∧ 0 < c ∧ 0 < d ∧ 0 < U ∧ 0 ≤ R ∧ 0 ≤ h ∧ h ≤ b ∧
  a+b+c+d+U+R=1 ∧ 4*a+3*b+2*c+d=L ∧ Common q g ∧
  P^2 ≤ 4*a*U ∧ Q^2 ≤ 4*d*h ∧ X^2 ≤ 4*(b-h)*U ∧ Y^2 ≤ 4*b*R ∧
  Z^2 ≤ 4*c*d*g^2 ∧ m ≤ P+Q+q*c ∧ v ≤ X+Y+Z ∧
  0 ≤ m ∧ 0 ≤ v ∧ W=m^2+v^2+y^2 ∧ L ≤ 4 ∧ v^2+2*y^2 ≤ (4-L)^2/4 ∧ W-v^2 ≤ 31/27 ∧
  0 ≤ r ∧ 2*r ≤ d ∧ 2*r^2+f^2 ≤ d^2 ∧ Z^2 ≤ 4*c*(d+r) ∧
  ce^2 ≤ c*(U+R) ∧ y ≤ 2*ce+f ∧ v^2 ≤ (4*(U+R)+6*c)*(b+d) ∧
  g^2+ce^2/(c*(U+R)) ≤ 2 ∧
  (∀ D t : ℝ, 0 ≤ t → t < D → D+(D-t)/2 ≤ (D-t)*D → g^2+t*(ce^2/(c*(U+R))) ≤ D) ∧
  W-v^2+v^2/320 ≤ 31/27 ∧ 0 ≤ q ∧ 0 ≤ g ∧ 0 ≤ f ∧ 0 ≤ y ∧
  0 ≤ X ∧ 0 ≤ Y ∧ 0 ≤ Z ∧ 0 ≤ ce ∧ 1/2 ≤ Λ ∧ Λ ≤ 1 ∧ 0 ≤ ρ ∧ ρ^2 ≤ Λ*(1-Λ) ∧
  Y^2 ≤ 4*b*R*Λ ∧ (X+Y)^2 ≤ 4*b*(U+R)*Λ ∧
  Family (g^2) (3/2-f^2/(8*d^2)) (ce^2/(c*(U+R))) ∧
  Family (g^2) (1.604-f/(4*d)) (ce^2/(c*(U+R))) ∧
  Family (g^2) (1+r/d) (ce^2/(c*(U+R))) ∧
  K ≤ 1+ρ ∧ Family (Z^2/(4*c*d)) K (ce^2/(c*(U+R)))

theorem family4 : Family (1.174^2) 1.39 (0.10555^2/(0.25*(0.082+0.0055))) := by
  intro p hp h1
  norm_num
  linarith only [sq_nonneg (p-0.144),hp,h1]

theorem chan : Chan 1.22380941 2.52 := by
  refine ⟨0.3125,0.21,0.25,0.14,0.082,0.0055,0.198,1,1.174,0.32,0.3329,
    0.0626,0.058,0.4385,0.9029,0.559,0.31,0.0989,0.07,0.10555,0.77,0.42,1.39,?_⟩
  have h : ∀ D t : ℝ, 0 ≤ t → t < D → D+(D-t)/2 ≤ (D-t)*D →
      1.174^2+t*(0.10555^2/(0.25*(0.082+0.0055))) ≤ D := fun D t => VPositive.all_slopes
        1.174 _ D t (by norm_num) (by norm_num) (by norm_num)
  have f1 := mono _ (1.174^2) _ (3/2-0.0989^2/(8*0.14^2)) _ family4 le_rfl (by norm_num) (by norm_num)
  have f2 := mono _ (1.174^2) _ (1.604-0.0989/(4*0.14)) _ family4 le_rfl (by norm_num) (by norm_num)
  have f3 := mono _ (1.174^2) _ (1+0.07/0.14) _ family4 le_rfl (by norm_num) (by norm_num)
  have f4 := mono _ (0.4385^2/(4*0.25*0.14)) _ 1.39 _ family4 (by norm_num) le_rfl (by norm_num)
  norm_num [Common] at h f1 f2 f3 f4 ⊢
  exact ⟨h,f1,f2,f3,f4⟩

theorem fourth : Axes 1.22380941 2.52 ∧ Chan 1.22380941 2.52 ∧
    (91 : ℝ) < 58+27*1.22380941 ∧ (58:ℝ)+27*1.22380941=91.04285407 :=
  ⟨axes,chan,by norm_num,by norm_num⟩
#print axioms mono
#print axioms freed
#print axioms family4
#print axioms chan
#print axioms fourth
end SharedJ
