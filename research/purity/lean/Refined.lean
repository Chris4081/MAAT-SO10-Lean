import TransferJ
import Mathlib.Tactic
noncomputable section
namespace SharedJ.Refined
open SharedR PositiveCap
set_option maxHeartbeats 5800000
def Axes (W L I : ℝ) : Prop :=
  ∃ a b c d e f g h i j P : ℝ,
  b ≤ a ∧ c ≤ b ∧ d ≤ c ∧ e ≤ d ∧ f ≤ e ∧ g ≤ f ∧ h ≤ g ∧ i ≤ h ∧ j ≤ i ∧
  a+b+c+d=L ∧ a^2+b^2+c^2+d^2-L^2/4=I ∧ a+b+c+d+e+f+g+h+i+j=4 ∧
  a^2+b^2+c^2+d^2+e^2+f^2+g^2+h^2+i^2+j^2=56/27 ∧
  High W a ∧ Low W j ∧
  (∃ R : ℝ, W-R ≤ 6*j*(1-j) ∧ SharedCap.First W j h R ∧
    SharedCap.Second W j h R ∧ SharedCap.Nested W j h f R) ∧
  Top3 W (a+b+c) P ∧ Delete3 a b c P

theorem axes : Axes 1.223796 2.52 (56/27 - 4*0.63^2 - 0.505^2 - 0.251^2 - 4*0.181^2) := by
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
def Chan (W L I : ℝ) : Prop :=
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
  K ≤ 1+ρ ∧ Family (Z^2/(4*c*d)) K (ce^2/(c*(U+R)))

theorem family4 : Family (1.17^2) 1.38 (0.105^2/(0.254*(0.0796+0.0054))) := by
  intro p hp h1
  norm_num
  linarith only [sq_nonneg (p-0.121),hp,h1]

theorem chan : Chan 1.223796 2.52 (56/27 - 4*0.63^2 - 0.505^2 - 0.251^2 - 4*0.181^2) := by
  refine ⟨0.309,0.212,0.254,0.14,0.0796,0.0054,0.19,0.985,1.17,0.3135,0.3224,
    0.083,0.059,0.438,0.886,0.58,0.32,0.11,0.057,0.105,0.79,0.40,1.38,?_⟩
  have h : ∀ D t : ℝ, 0 ≤ t → t < D → D+(D-t)/2 ≤ (D-t)*D →
      1.17^2+t*(0.105^2/(0.254*(0.0796+0.0054))) ≤ D := fun D t => VPositive.all_slopes
        1.17 _ D t (by norm_num) (by norm_num) (by norm_num)
  have f1 := mono _ (1.17^2) _ (3/2-0.11^2/(8*0.14^2)) _ family4 le_rfl (by norm_num) (by norm_num)
  have f2 := mono _ (1.17^2) _ (1.604-0.11/(4*0.14)) _ family4 le_rfl (by norm_num) (by norm_num)
  have f3 := mono _ (1.17^2) _ (1+0.057/0.14) _ family4 le_rfl (by norm_num) (by norm_num)
  have f4 := mono _ (0.438^2/(4*0.254*0.14)) _ 1.38 _ family4 (by norm_num) le_rfl (by norm_num)
  norm_num [Common] at h f1 f2 f3 f4 ⊢
  refine ⟨h,f1,f2,f3,?_,f4⟩
  refine ⟨0.05,by norm_num,by norm_num,by norm_num,1.09,by norm_num,?_,0.086,by norm_num,0.108,by norm_num,by norm_num⟩
  have b : 0.223 ≤ Real.sqrt 0.05 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 0.05 by norm_num),Real.sqrt_nonneg 0.05]
  have c : 1.962 ≤ Real.sqrt 3.85 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3.85 by norm_num),Real.sqrt_nonneg 3.85]
  norm_num at b c ⊢
  linarith only [b,c]


def I4 : ℝ := 56/27 - 4*0.63^2 - 0.505^2 - 0.251^2 - 4*0.181^2
theorem fourthB : Axes 1.223796 2.52 I4 ∧ Chan 1.223796 2.52 I4 ∧
    (91 : ℝ) < 58+27*1.223796 ∧ (58:ℝ)+27*1.223796=91.042492 :=
  ⟨axes,chan,by norm_num,by norm_num⟩

-- The older dispersion test excludes exactly the first set of block data.
theorem cutA (z k u x : ℝ) (hz : 0 ≤ z) (hi : z ≤ 1/3)
    (hb : 0.198 ≤ (1-z)*0.21) (hk : 0 < k) (kc : k ≤ (Real.sqrt z+Real.sqrt (4-3*z))/2)
    (hu : 0 ≤ u) (hx : 0 ≤ x) (need : I4 ≤ (u+x)^2)
    (uf : u^2+0.3329^2/(2*(1-z)) ≤ 3/4*(0.21-0.14)^2+2*0.21*0.14)
    (xc : 0.25^2 ≤ k^2*(0.25^2-x^2)) : False := by
  have lim : z ≤ 0.058 := by linarith
  have lower : (0.3329:ℝ)^2/2 ≤ 0.3329^2/(2*(1-z)) := by
    apply (le_div_iff₀ (by linarith : 0 < 2*(1-z))).mpr
    linarith
  have ub : u ≤ 0.085 := by nlinarith only [uf,lower]
  have sc := Real.sq_sqrt hz
  have tc := Real.sq_sqrt (show 0 ≤ 4-3*z by linarith)
  have bound : k ≤ 1.10 := by
    linarith only [kc,sc,tc,lim,sq_nonneg (Real.sqrt z-0.24),sq_nonneg (Real.sqrt (4-3*z)-1.96)]
  have bx : 0 < 0.25^2-x^2 := by
    by_contra! h
    linarith only [xc,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg k) h]
  have xx := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hk.le bound 2) bx.le
  have ux : x ≤ 0.105 := by nlinarith only [xx,xc]
  unfold I4 at need
  linarith only [need,pow_le_pow_left₀ (add_nonneg hu hx) (add_le_add ub ux) 2]

#print axioms axes
#print axioms family4
#print axioms chan
#print axioms fourthB
#print axioms cutA
end SharedJ.Refined
