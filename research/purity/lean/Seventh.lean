import Fifth
import Joint
noncomputable section
namespace Polar
open SharedJ SharedJ.Refined SharedR PositiveCap
set_option maxHeartbeats 8500000

theorem axes7 : Axes 1.22249505 2.52 (56/27 - 4*0.63^2 - 0.505^2 - 0.251^2 - 4*0.181^2) := by
  let r := Real.sqrt (7291/27000000)
  have sq : r^2=7291/27000000 := Real.sq_sqrt (by norm_num)
  have pos : 0 ≤ r := Real.sqrt_nonneg _
  have lo : 0.016 ≤ r := by nlinarith
  have hi : r ≤ 0.017 := by nlinarith
  refine ⟨0.726,0.726,0.534+r,0.534-r,0.505,0.251,0.181,0.181,0.181,0.181,0.329,
    le_rfl,by linarith,by linarith,by linarith,by norm_num,by norm_num,
    le_rfl,le_rfl,le_rfl,by ring,by linarith only [sq],by ring,by linarith only [sq],?_,?_,?_,?_,deletion r hi⟩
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

-- An abstract witness. The sign of u matters. It need not be the length of CE.
def Extra (c d e f η Z j L y q : ℝ) : Prop :=
  q ≤ 1 ∧ j+0.35*f ≤ (1.4995+|L-0.8|)*d ∧
  ∃ s t w r u : ℝ,
  0 < t ∧ t ≤ s ∧ s^2+t^2=1 ∧ f*s ≤ d*w ∧ f*t ≤ d*(1-w) ∧
  0 ≤ r ∧ r ≤ t^2*w+s^2*(1-w) ∧
  u^2 ≤ η^2 ∧ y^2=4*η^2+f^2+4*f*u ∧
  (∀ p : ℝ, 0 ≤ p → (1+p)*Z^2 ≤ 4*(j+p*d*r)*(c*(1+p)-p*u^2/e)) ∧
  (∀ l A : ℝ, 0 ≤ l → VB.Allows L 1.4 l A → j+l*(f/s) ≤ A*d) ∧
  (∀ l A : ℝ, 0 ≤ l → VB.Allows L 1.4 l A → j+l*(f*(s+t)) ≤ A*d)

theorem slope7 (l M : ℝ) (hl : 0 ≤ l) (test : VB.Allows 0.8 1.4 l M) :
    0.1263*1.28+l*0.0769167 ≤ M*0.1263 := by
  obtain ⟨a,b,c,_⟩ := test
  linarith only [VB.quad _ _ l 2 5 (sub_nonneg.mpr a) (sub_nonneg.mpr b) c,hl]

theorem extra7 : Extra 0.27045 0.1263 0.0952 0.0769167 0.13885 0.40975
    (0.1263*1.28) 0.8 0.34 0.9997 := by
  refine ⟨by norm_num,by norm_num,1200/1201,49/1201,0.61,0.318,
    (0.34^2-4*0.13885^2-0.0769167^2)/(4*0.0769167),
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,
    by norm_num,by norm_num,by norm_num,?_,?_,?_⟩
  · intro p _
    norm_num
    linarith only [sq_nonneg (p-0.52),sq_nonneg (p-0.53)]
  all_goals
    intro l A hl h
    obtain ⟨a,b,c,_⟩ := h
    linarith only [VB.quad _ _ l 2 5 (sub_nonneg.mpr a) (sub_nonneg.mpr b) c,hl]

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
  (∃ j, VB.Test b c d U R h f ce X Y Z Λ ρ j ∧ Extra c d (U+R) f ce Z j Λ y q)

theorem weighted7 : Family (1.109^2) (1.28) ((0.13885)^2/(0.27045*(0.089+0.0062))) := by
  intro p hp h1
  norm_num
  linarith only [sq_nonneg (p-0.52),sq_nonneg (p-0.53),hp,h1]

theorem seventh :
    Axes 1.22249505 2.52 I4 ∧ Extended 1.22249505 2.52 I4 ∧
    (91 : ℝ) < 58+27*1.22249505 ∧ (58:ℝ)+27*1.22249505=91.00736635 := by
  refine ⟨axes7,?_,by norm_num,by norm_num⟩
  refine ⟨0.32865,0.1794,0.27045,0.1263,0.089,0.0062,0.15227,0.9997,1.109,0.34204,0.27730,
    0.09825,0.0537,0.40975,0.8896,0.5617,0.34,(0.0769167),0.06,(0.13885),0.8,0.40,(1.28),?_⟩
  have h : ∀ D t : ℝ, 0 ≤ t → t < D → D+(D-t)/2 ≤ (D-t)*D →
      1.109^2+t*((0.13885)^2/(0.27045*(0.089+0.0062))) ≤ D := fun D t => VPositive.all_slopes
        1.109 _ D t (by norm_num) (by norm_num) (by norm_num)
  have f1 := SharedJ.mono _ (1.109^2) _ (3/2-(0.0769167)^2/(8*0.1263^2)) _ weighted7 le_rfl (by norm_num) (by norm_num)
  have f2 := SharedJ.mono _ (1.109^2) _ (1.604-(0.0769167)/(4*0.1263)) _ weighted7 le_rfl (by norm_num) (by norm_num)
  have f3 := SharedJ.mono _ (1.109^2) _ (1+0.06/0.1263) _ weighted7 le_rfl (by norm_num) (by norm_num)
  have f4 := SharedJ.mono _ (0.40975^2/(4*0.27045*0.1263)) _ (1.28) _ weighted7 (by norm_num) le_rfl (by norm_num)
  have ht : VB.Test 0.1794 0.27045 0.1263 0.089 0.0062 0.15227 (0.0769167) (0.13885) 0.09825 0.0537 0.40975 0.8 0.4 (0.1263*(1.28)) := by
    refine ⟨by norm_num,⟨0.09825^2/(4*0.089),0.0537^2/(4*0.0062),by norm_num⟩,by norm_num,?_,?_⟩
    · norm_num
      have ha := slope7
      norm_num at ha
      exact ha
    · norm_num at f4 ⊢
      exact f4
  have co : Common 0.9997 1.109 := ⟨by norm_num,Or.inl (by norm_num)⟩
  have ee := extra7
  norm_num [I4] at h f1 f2 f3 f4 ht ee co ⊢
  refine ⟨co,h,f1,f2,f3,?_,f4,_,ht,ee⟩
  refine ⟨0.067,by norm_num,by norm_num,by norm_num,1.1038,by norm_num,?_,0.07882,by norm_num,0.1146,by norm_num,by norm_num⟩
  have b : 0.2588 ≤ Real.sqrt 0.067 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 0.067 by norm_num),Real.sqrt_nonneg 0.067]
  have c : 1.949 ≤ Real.sqrt 3.799 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3.799 by norm_num),Real.sqrt_nonneg 3.799]
  norm_num at b c ⊢
  linarith only [b,c]

#print axioms axes7
#print axioms slope7
#print axioms extra7
#print axioms weighted7
#print axioms seventh
end Polar
