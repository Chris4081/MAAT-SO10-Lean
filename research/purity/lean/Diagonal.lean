import Complement
noncomputable section
namespace VPositive
open PositiveCap
set_option maxHeartbeats 4800000
variable {E J G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup J] [NormedAddCommGroup G]

-- The frame here is chosen by CE, independently of the earlier skew frame of F.
-- The two selected rows 12 and 34 are counted twice. No hypothesis on Q is used.
theorem diagonal (W : J → E → G) (cap : ∀ a b, ‖W a b‖ ≤ ‖a‖*‖b‖)
    (j : Rows J) (F : Rows E) (unit : mass j = 1) :
    product W j F + wedgeNorm W j.a j.b F.a F.b + wedgeNorm W j.c j.d F.c F.d
      ≤ 2*mass F := by
  have t := congrArg (fun x => x * mass F) unit
  have h := four W cap j F unit
  unfold mass left right at t h ⊢
  unfold dotL dotR at h
  linarith only [h,t,one W cap j.a j.b F.a F.b,one W cap j.c j.d F.c F.d,
    sq_nonneg (‖j.a‖*‖F.a‖-‖j.b‖*‖F.b‖),
    sq_nonneg (‖j.c‖*‖F.c‖-‖j.d‖*‖F.d‖),
    sq_nonneg (‖j.a‖*‖F.c‖-‖j.c‖*‖F.a‖),
    sq_nonneg (‖j.a‖*‖F.d‖-‖j.d‖*‖F.a‖),
    sq_nonneg (‖j.b‖*‖F.c‖-‖j.c‖*‖F.b‖),
    sq_nonneg (‖j.b‖*‖F.d‖-‖j.d‖*‖F.b‖)]

-- u,v are the norms on the two diagonal rows and the four others of normalized C.
-- x,y are the corresponding norms for the dual vector star(JF) with unit F.
theorem ce_cf (u v x y s g : ℝ)
    (mass : u^2+v^2=1) (ce : s ≤ u^2) (diag : 2*x^2+y^2 ≤ 2)
    (hg : 0 ≤ g) (gv : g ≤ u*x+v*y) : g^2+s ≤ 2 := by
  have h : (u*x+v*y)^2 ≤ u^2+2*v^2 := by
    linarith only [sq_nonneg (u*y-2*v*x),
      mul_le_mul_of_nonneg_left diag (show 0 ≤ u^2+2*v^2 by positivity)]
  linarith only [pow_le_pow_left₀ hg gv 2,h,ce,mass]

theorem cut_second : (2 : ℝ) < 1.22^2 + 0.125^2/(0.25*0.0875) := by norm_num

theorem all_slopes (g s D t : ℝ) (gs : g^2+s ≤ 2) (gc : g^2 ≤ 3/2) (sc : s ≤ 1)
    (ht : 0 ≤ t) (hd : t < D) (hc : D+(D-t)/2 ≤ (D-t)*D) : g^2+t*s ≤ D := by
  have p := lt_of_le_of_lt ht hd
  have a : 1+t ≤ D := by
    by_contra! h
    linarith only [hc,sub_pos.mpr hd,mul_lt_mul_of_pos_right h p]
  by_cases f : 1 ≤ t
  · linarith only [gs,a,mul_le_mul_of_nonneg_left sc (sub_nonneg.mpr f)]
  have l : 1.5+0.5*t ≤ D := by
    by_contra! h
    linarith only [hc,sq_nonneg t,mul_lt_mul_of_pos_right h p,
      mul_nonneg ht (sub_nonneg.mpr (le_of_not_ge f)),mul_le_mul_of_nonneg_left a ht]
  linarith only [l,gc,gs,mul_le_mul_of_nonneg_left gc (sub_nonneg.mpr (le_of_not_ge f)),
    mul_le_mul_of_nonneg_left gs ht]

def Both (W L : ℝ) : Prop :=
  ∃ a b c d U R h q g P Q X Y Z m v y f r ce : ℝ,
  0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ 0 ≤ U ∧ 0 ≤ R ∧ 0 ≤ h ∧ h ≤ b ∧
  a+b+c+d+U+R=1 ∧ 4*a+3*b+2*c+d=L ∧ Common q g ∧
  P^2 ≤ 4*a*U ∧ Q^2 ≤ 4*d*h ∧ X^2 ≤ 4*(b-h)*U ∧ Y^2 ≤ 4*b*R ∧
  Z^2 ≤ 4*c*d*g^2 ∧ m ≤ P+Q+q*c ∧ v ≤ X+Y+Z ∧
  0 ≤ m ∧ 0 ≤ v ∧ W=m^2+v^2+y^2 ∧ L ≤ 4 ∧ v^2+2*y^2 ≤ (4-L)^2/4 ∧ W-v^2 ≤ 31/27 ∧
  0 ≤ r ∧ 2*r ≤ d ∧ 2*r^2+f^2 ≤ d^2 ∧ Z^2 ≤ 4*c*(d+r) ∧
  ce^2 ≤ c*(U+R) ∧ y ≤ 2*ce+f ∧ v^2 ≤ (4*(U+R)+6*c)*(b+d) ∧
  g^2+ce^2/(c*(U+R)) ≤ 2 ∧
  ∀ D t : ℝ, 0 ≤ t → t < D → D+(D-t)/2 ≤ (D-t)*D → g^2+t*(ce^2/(c*(U+R))) ≤ D

theorem final_gap : Both 1.225128 2.52 ∧
    91 < 58+27*(1.225128 : ℝ) ∧ (1.225128:ℝ)-0.568^2+0.568^2/320 ≤ 31/27 := by
  refine ⟨?_,by norm_num⟩
  refine ⟨0.3125,0.21,0.25,0.14,0.082,0.0055,0.198,1,1.22,0.32,0.328,
    0.062,0.067,0.45,0.898,0.568,0.31,0.0989,0.07,0.10555,?_⟩
  norm_num [Common]
  intro D t ht hd hc
  have a := all_slopes 1.22 (0.10555^2/(0.25*0.0875)) D t
    (by norm_num) (by norm_num) (by norm_num) ht hd hc
  norm_num at a
  exact a

#print axioms diagonal
#print axioms ce_cf
#print axioms cut_second
#print axioms all_slopes
#print axioms final_gap
end VPositive
