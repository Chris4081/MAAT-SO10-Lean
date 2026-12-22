import Fifth
import Joint
noncomputable section
namespace Columns
open SharedJ SharedJ.Refined SharedR PositiveCap
set_option maxHeartbeats 8500000

theorem slope6 (l M : ℝ) (hl : 0 ≤ l) (test : VB.Allows 0.8 1.4 l M) :
    0.14*(5937/4585)+l*(264/3275) ≤ M*0.14 := by
  obtain ⟨a,b,c,_⟩ := test
  linarith only [VB.quad _ _ l 12 27 (sub_nonneg.mpr a) (sub_nonneg.mpr b) c,hl]

-- Additional scalar tests, using two distinct singular pairs of the normalized F-square.
def Extra (c d e f η Z j L : ℝ) : Prop :=
  j+0.35*f ≤ (1.4995+|L-0.8|) * d ∧
  (∀ p : ℝ, 0 ≤ p → (1+p)*Z^2 ≤ 4*(j+p*d/2)*(c*(1+p)-p*η^2/e)) ∧
  (∃ s t b : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s^2+t^2=1 ∧ t ≤ s ∧ 0 ≤ b ∧ b ≤ 1 ∧
    f*s ≤ d*b ∧ f*t ≤ d*(1-b) ∧ t^2*b+s^2*(1-b)=1/2 ∧
    ∀ l A : ℝ, 0 ≤ l → VB.Allows L 1.4 l A → j+l*(f/s) ≤ A*d)

theorem extra6 : Extra 0.254 0.14 0.085 (264/3275) (392/3275) 0.4107 (0.14*(5937/4585)) 0.8 := by
  refine ⟨by norm_num,?_,?_⟩
  · intro p _
    norm_num
    linarith only [sq_nonneg (p-0.743),sq_nonneg (p-0.744)]
  · refine ⟨45/53,28/53,1/2,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,
      by norm_num,by norm_num,by norm_num,by norm_num,?_⟩
    intro l A hl h
    obtain ⟨a,b,c,_⟩ := h
    linarith only [VB.quad _ _ l 12 27 (sub_nonneg.mpr a) (sub_nonneg.mpr b) c,hl]

def Extended (W L I : ℝ) : Prop :=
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
  (∃ j, VB.Test b c d U R h f ce X Y Z Λ ρ j ∧ Extra c d (U+R) f ce Z j Λ)

theorem weighted6 : Family (1.10^2) (5937/4585) ((392/3275)^2/(0.254*(0.079+0.006))) := by
  intro p hp h1
  norm_num
  linarith only [sq_nonneg (p-0.2),hp,h1]

theorem sixth :
    Axes 1.223796 2.52 I4 ∧ Extended 1.223796 2.52 I4 ∧
    (91 : ℝ) < 58+27*1.223796 ∧ (58:ℝ)+27*1.223796=91.042492 := by
  refine ⟨axes,?_,by norm_num,by norm_num⟩
  refine ⟨0.309,0.212,0.254,0.14,0.079,0.006,0.171,1.0405,1.10,0.3124,0.3094,
    0.1138,0.0555,0.4107,0.886,0.58,0.32,(264/3275),0.068,(392/3275),0.8,0.40,(5937/4585),?_⟩
  have h : ∀ D t : ℝ, 0 ≤ t → t < D → D+(D-t)/2 ≤ (D-t)*D →
      1.10^2+t*((392/3275)^2/(0.254*(0.079+0.006))) ≤ D := fun D t => VPositive.all_slopes
        1.10 _ D t (by norm_num) (by norm_num) (by norm_num)
  have f1 := SharedJ.mono _ (1.10^2) _ (3/2-(264/3275)^2/(8*0.14^2)) _ weighted6 le_rfl (by norm_num) (by norm_num)
  have f2 := SharedJ.mono _ (1.10^2) _ (1.604-(264/3275)/(4*0.14)) _ weighted6 le_rfl (by norm_num) (by norm_num)
  have f3 := SharedJ.mono _ (1.10^2) _ (1+0.068/0.14) _ weighted6 le_rfl (by norm_num) (by norm_num)
  have f4 := SharedJ.mono _ (0.4107^2/(4*0.254*0.14)) _ (5937/4585) _ weighted6 (by norm_num) le_rfl (by norm_num)
  have ht : VB.Test 0.212 0.254 0.14 0.079 0.006 0.171 (264/3275) (392/3275) 0.1138 0.0555 0.4107 0.8 0.4 (0.14*(5937/4585)) := by
    refine ⟨by norm_num,⟨0.1138^2/(4*0.079),0.0555^2/(4*0.006),by norm_num⟩,by norm_num,?_,?_⟩
    · norm_num
      have ha := slope6
      norm_num at ha
      exact ha
    · norm_num at f4 ⊢
      exact f4
  have co : Common 1.0405 1.10 := ⟨by norm_num,Or.inr ⟨0.60,by norm_num⟩⟩
  have ee := extra6
  norm_num [I4] at h f1 f2 f3 f4 ht ee co ⊢
  refine ⟨co,h,f1,f2,f3,?_,f4,_,ht,ee⟩
  refine ⟨0.08,by norm_num,by norm_num,by norm_num,1.1108,by norm_num,?_,0.1055,by norm_num,0.0885,by norm_num,by norm_num⟩
  have b : 0.2828 ≤ Real.sqrt 0.08 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 0.08 by norm_num),Real.sqrt_nonneg 0.08]
  have c : 1.939 ≤ Real.sqrt 3.76 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3.76 by norm_num),Real.sqrt_nonneg 3.76]
  norm_num at b c ⊢
  linarith only [b,c]

#print axioms slope6
#print axioms extra6
#print axioms weighted6
#print axioms sixth
end Columns
