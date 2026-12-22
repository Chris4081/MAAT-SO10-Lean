import Bridge
import Mathlib.Tactic.Positivity
import Mathlib.Data.Real.Sqrt
open PositiveCap
noncomputable section
namespace VPositive
set_option maxHeartbeats 4200000

-- s is the mass of the normalized C projected onto the single external direction star E.
-- x and y are the norms of the two projections of the real Riesz vector for CF.
theorem complement (x y u v s g D t : ℝ)
    (hu : u^2=s) (hv : v^2=1-s) (hx : x^2 ≤ 1) (hxy : x^2+y^2 ≤ 3/2)
    (hg : 0 ≤ g) (gv : g ≤ u*x+v*y) (ht : 0 ≤ t) (hd : t < D)
    (hc : D+(D-t)/2 ≤ (D-t)*D) :
    g^2+t*s ≤ D := by
  have a := sub_pos.mpr hd
  have p := lt_of_le_of_lt ht hd
  have cap : D*x^2+(D-t)*y^2 ≤ (D-t)*D := by
    linarith only [hc,mul_le_mul_of_nonneg_left hx ht,mul_le_mul_of_nonneg_left hxy a.le]
  have z : 0 ≤ (D-t)*u^2+D*v^2 := by positivity
  have sc : ((D-t)*D)*(u*x+v*y)^2 ≤ ((D-t)*u^2+D*v^2)*((D-t)*D) := by
    linarith only [mul_le_mul_of_nonneg_left cap z,sq_nonneg ((D-t)*u*y-D*v*x)]
  have fac : (D-t)*u^2+D*v^2=D-t*s := by rw [hu,hv]; ring
  rw [fac,mul_comm (D-t*s)] at sc
  have q := le_of_mul_le_mul_left sc (mul_pos a p)
  linarith only [q,pow_le_pow_left₀ hg gv 2]

theorem fixed_complement (x y u v s g : ℝ)
    (hu : u^2=s) (hv : v^2=1-s) (hx : x^2 ≤ 1) (hxy : x^2+y^2 ≤ 3/2)
    (hg : 0 ≤ g) (gv : g ≤ u*x+v*y) :
    g^2+s ≤ 2.281 := by
  simpa only [one_mul] using complement x y u v s g 2.281 1 hu hv hx hxy hg gv
    (by norm_num) (by norm_num) (by norm_num)

theorem cut_first : (2.281 : ℝ) < 1.22^2 + 0.14^2/(0.25*0.0875) := by norm_num

-- With ce reduced to 0.125 instead of 0.14, one scalar tuple survives every tangent.
theorem survives (D t : ℝ) (ht : 0 ≤ t) (hd : t < D)
    (hc : D+(D-t)/2 ≤ (D-t)*D) :
    (1.22 : ℝ)^2 + t*(0.125^2/(0.25*0.0875)) ≤ D := by
  have p := Real.sq_sqrt (show (0:ℝ) ≤ 5/7 by norm_num)
  have q := Real.sq_sqrt (show (0:ℝ) ≤ 2/7 by norm_num)
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 1/2 by norm_num)
  have u : (0.845:ℝ) ≤ Real.sqrt (5/7) := by
    nlinarith [Real.sqrt_nonneg (5/7)]
  have v : (0.534:ℝ) ≤ Real.sqrt (2/7) := by
    nlinarith [Real.sqrt_nonneg (2/7)]
  have y : (0.707:ℝ) ≤ Real.sqrt (1/2) := by
    nlinarith [Real.sqrt_nonneg (1/2)]
  exact complement 1 (Real.sqrt (1/2)) (Real.sqrt (5/7)) (Real.sqrt (2/7))
    _ _ _ _ (by rw [p]; norm_num) (by rw [q]; norm_num) (by norm_num)
    (by linarith) (by norm_num)
    (by linarith only [u,mul_le_mul v y (by norm_num) (Real.sqrt_nonneg _)]) ht hd hc

def Additional (W L : ℝ) : Prop :=
  ∃ a b c d U R h q g P Q X Y Z m v y f r ce : ℝ,
  0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ 0 ≤ U ∧ 0 ≤ R ∧ 0 ≤ h ∧ h ≤ b ∧
  a+b+c+d+U+R=1 ∧ 4*a+3*b+2*c+d=L ∧ Common q g ∧
  P^2 ≤ 4*a*U ∧ Q^2 ≤ 4*d*h ∧ X^2 ≤ 4*(b-h)*U ∧ Y^2 ≤ 4*b*R ∧
  Z^2 ≤ 4*c*d*g^2 ∧ m ≤ P+Q+q*c ∧ v ≤ X+Y+Z ∧
  0 ≤ m ∧ 0 ≤ v ∧ W=m^2+v^2+y^2 ∧ L ≤ 4 ∧ v^2+2*y^2 ≤ (4-L)^2/4 ∧ W-v^2 ≤ 31/27 ∧
  0 ≤ r ∧ 2*r ≤ d ∧ 2*r^2+f^2 ≤ d^2 ∧ Z^2 ≤ 4*c*(d+r) ∧
  ce^2 ≤ c*(U+R) ∧ y ≤ 2*ce+f ∧ v^2 ≤ (4*(U+R)+6*c)*(b+d) ∧
  ∀ D t : ℝ, 0 ≤ t → t < D → D+(D-t)/2 ≤ (D-t)*D → g^2+t*(ce^2/(c*(U+R))) ≤ D

theorem gap_more : Additional 1.225128 2.52 ∧
    91 < 58+27*(1.225128 : ℝ) ∧ (1.225128:ℝ)-0.568^2+0.568^2/320 ≤ 31/27 := by
  refine ⟨?_,by norm_num⟩
  refine ⟨0.3125,0.21,0.25,0.14,0.082,0.0055,0.198,1,1.22,0.32,0.328,
    0.062,0.067,0.45,0.898,0.568,0.31,0.06,0.07,0.125,?_⟩
  norm_num [PositiveCap.Common]
  intro D t ht hd hc
  have a := survives D t ht hd hc
  norm_num at a
  exact a

#print axioms complement
#print axioms fixed_complement
#print axioms cut_first
#print axioms survives
#print axioms gap_more
end VPositive
