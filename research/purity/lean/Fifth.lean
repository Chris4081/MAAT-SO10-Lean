import Refined
import Envelope
import FreshGlobal
noncomputable section
namespace VB
open SharedJ SharedJ.Refined SharedR PositiveCap
set_option maxHeartbeats 8000000

-- A common certificate for EVERY positive or zero slope. The test
-- vector (3,8) in the 0/2 matrix suffices by itself.
theorem allSlopes (l M : ℝ) (hl : 0 ≤ l) (test : Allows 0.8 1.4 l M) :
    0.14*1.325+l*0.09 ≤ M*0.14 := by
  obtain ⟨a,b,c,_⟩ := test
  linarith only [quad _ _ l 3 8 (sub_nonneg.mpr a) (sub_nonneg.mpr b) c,hl]

def Test (b c d U R h f ce X Y Z L r j : ℝ) : Prop :=
  r^2=L*(1-L) ∧ (∃ x w : ℝ, 0 ≤ x ∧ 0 ≤ w ∧ x ≤ b-h ∧ x+w ≤ b*L ∧
   X^2=4*U*x ∧ Y^2=4*R*w) ∧ 0 ≤ j ∧
  (∀ l M, 0 ≤ l → Allows L (1+r) l M → j+l*f ≤ M*d) ∧
  Family (Z^2/(4*c*d)) (j/d) (ce^2/(c*(U+R)))

def Combined (W L I : ℝ) : Prop :=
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
  (∃ z k u x : ℝ, 0 ≤ z ∧ z ≤ 1/3 ∧ h ≤ (1-z)*b ∧
    0 < k ∧ k ≤ (Real.sqrt z+Real.sqrt (4-3*z))/2 ∧
    0 ≤ u ∧ 0 ≤ x ∧ I ≤ (u+x)^2 ∧
    u^2+Q^2/(2*(1-z)) ≤ 3/4*(b-d)^2+2*b*d ∧ (q*c)^2 ≤ k^2*(c^2-x^2)) ∧
  K ≤ 1+ρ ∧ Family (Z^2/(4*c*d)) K (ce^2/(c*(U+R))) ∧
  (∃ j, Test b c d U R h f ce X Y Z Λ ρ j)

theorem weighted5 : Family (1.14^2) 1.325 (0.115^2/(0.254*(0.079+0.006))) := by
  intro p hp h1
  norm_num
  linarith only [sq_nonneg (p-0.236),hp,h1]

theorem fifth :
    Axes 1.223796 2.52 I4 ∧ Combined 1.223796 2.52 I4 ∧
    (91 : ℝ) < 58+27*1.223796 ∧ (58:ℝ)+27*1.223796=91.042492 := by
  refine ⟨axes,?_,by norm_num,by norm_num⟩
  refine ⟨0.309,0.212,0.254,0.14,0.079,0.006,0.1825,1,1.14,0.3124,0.3196,
    0.096,0.057,0.427,0.886,0.58,0.32,0.09,0.068,0.115,0.8,0.40,1.325,?_⟩
  have h : ∀ D t : ℝ, 0 ≤ t → t < D → D+(D-t)/2 ≤ (D-t)*D →
      1.14^2+t*(0.115^2/(0.254*(0.079+0.006))) ≤ D := fun D t => VPositive.all_slopes
        1.14 _ D t (by norm_num) (by norm_num) (by norm_num)
  have f1 := mono _ (1.14^2) _ (3/2-0.09^2/(8*0.14^2)) _ weighted5 le_rfl (by norm_num) (by norm_num)
  have f2 := mono _ (1.14^2) _ (1.604-0.09/(4*0.14)) _ weighted5 le_rfl (by norm_num) (by norm_num)
  have f3 := mono _ (1.14^2) _ (1+0.068/0.14) _ weighted5 le_rfl (by norm_num) (by norm_num)
  have f4 := mono _ (0.427^2/(4*0.254*0.14)) _ 1.325 _ weighted5 (by norm_num) le_rfl (by norm_num)
  have ht : Test 0.212 0.254 0.14 0.079 0.006 0.1825 0.09 0.115 0.096 0.057 0.427 0.8 0.4 (0.14*1.325) := by
    refine ⟨by norm_num,⟨0.096^2/(4*0.079),0.057^2/(4*0.006),by norm_num⟩,by norm_num,?_,?_⟩
    · norm_num
      have ha := allSlopes
      norm_num at ha
      exact ha
    · norm_num at f4 ⊢
      exact f4
  norm_num [Common,I4] at h f1 f2 f3 f4 ht ⊢
  refine ⟨h,f1,f2,f3,?_,f4,_,ht⟩
  refine ⟨0.065,by norm_num,by norm_num,by norm_num,1.10,by norm_num,?_,0.09,by norm_num,0.104,by norm_num,by norm_num⟩
  have b : 0.254 ≤ Real.sqrt 0.065 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 0.065 by norm_num),Real.sqrt_nonneg 0.065]
  have c : 1.95 ≤ Real.sqrt 3.805 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3.805 by norm_num),Real.sqrt_nonneg 3.805]
  norm_num at b c ⊢
  linarith only [b,c]

#print axioms allSlopes
#print axioms weighted5
#print axioms fifth
end VB
