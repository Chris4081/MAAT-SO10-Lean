import Station
noncomputable section
namespace DoubleStep
set_option maxHeartbeats 8500000

theorem packed (a b c d e f g h i j : ℝ)
    (ord : b ≤ a ∧ c ≤ b ∧ d ≤ c ∧ e ≤ d ∧ f ≤ e ∧ g ≤ f ∧ h ≤ g ∧ i ≤ h ∧ j ≤ i)
    (tr : a+b+c+d+e+f+g+h+i+j=4)
    (sqtr : a^2+b^2+c^2+d^2+e^2+f^2+g^2+h^2+i^2+j^2=56/27)
    (cut : 0.2224 < j) : 0.675 < a := by
  by_contra! hA
  obtain ⟨o1,o2,o3,o4,o5,o6,o7,o8,o9⟩ := ord
  have B (x : ℝ) (hi : x ≤ 0.675) (lo : d ≤ x) :
      0 ≤ (0.675-x)*(x+0.675-(d+0.6406)) := mul_nonneg (by linarith) (by linarith)
  have E (x : ℝ) (hi : x ≤ d) (lo : j ≤ x) :
      0 ≤ (0.2224-x)*(x+0.2224-(d+0.6406)) := mul_nonneg_of_nonpos_of_nonpos
        (by linarith) (by linarith)
  linarith only [sqtr,congrArg (fun x : ℝ => (d+0.6406)*x) tr,
    B a hA (by linarith),B b (by linarith) (by linarith),B c (by linarith) o3,
    E e o4 (by linarith),E f (by linarith) (by linarith),E g (by linarith) (by linarith),
    E h (by linarith) (by linarith),E i (by linarith) o9,E j (by linarith) le_rfl]

theorem stationary (W a b c d e f g h i j m C K R G P U : ℝ)
    (ord : b ≤ a ∧ c ≤ b ∧ d ≤ c ∧ e ≤ d ∧ f ≤ e ∧ g ≤ f ∧ h ≤ g ∧ i ≤ h ∧ j ≤ i)
    (tr : a+b+c+d+e+f+g+h+i+j=4)
    (sqtr : a^2+b^2+c^2+d^2+e^2+f^2+g^2+h^2+i^2+j^2=56/27)
    (hw : 31/27 ≤ W) (hm0 : 0 ≤ m) (hj : 0 ≤ j)
    (hsp : 56/27 ≤ 4*(a+j)-10*a*j)
    (upper : a+b+c+d ≤ 8/3)
    (ct : K ≤ a*(a+b+c+d-56/27)) (cb : C ≤ (16/27)*j)
    (del : 2*((1-2*j)*W+2*m*C) ≤ 52/27-8*j+2*(C+56/27*j)+4*j^2-P)
    (p0 : 2*j^2 ≤ P)
    (pre : 2*j^2-0.4*(C+j*(20/27-2*j/3))-0.04*(56/27-j^2-(4-j)^2/9) ≤ P)
    (p1 : 2*j^2-0.554*(C+j*(20/27-2*j/3))-0.076729*(56/27-j^2-(4-j)^2/9) ≤ P)
    (station : R=(1-2*a)*W+2*m*K) (r0 : 0 ≤ R)
    (prod : W-R ≤ 4*(1-a)*(a+G)) (gain : 6*G^2 ≤ 4*a^2-U)
    (cs : 2*a^2+2*1.277*(K+a*(20/27-2*a/3))-1.277^2*(56/27-a^2-(4-a)^2/9) ≤ U) :
    0.6385 < m := by
  have hm : 3/5 < m := by
    obtain ⟨o1,o2,o3,o4,o5,o6,o7,o8,o9⟩ := ord
    have top := mul_le_mul_of_nonneg_left ct (show 0 ≤ 2*m by linarith)
    exact Variation.Station.three_fifths W m a j (a+b+c+d-56/27) C P hw hm0
      (by linarith) hj (by linarith) hsp (by linarith only [top,r0,station])
      (by linarith) (by linarith) cb del p0 pre
  by_contra! mc
  have cut : 0.2224 < j := by
    by_contra! h
    have low : (10-20*j)/27-2*j^2+(P-2*j^2) ≤ (2-4*m)*C := by
      linarith only [del,mul_le_mul_of_nonneg_left hw (show 0 ≤ 1-2*j by linarith)]
    have j2 := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 0.2224+j by linarith)
    have neg : C < 0 := by
      by_contra! hC
      linarith only [low,p0,h,j2,mul_nonneg hC (show 0 ≤ 4*m-2 by linarith)]
    linarith only [low,p1,h,j2,mul_nonneg (sub_nonneg.mpr mc) (neg_nonneg.mpr neg.le)]
  have big := packed a b c d e f g h i j ord tr sqtr cut
  have kp : 0 ≤ K := by
    by_contra! neg
    linarith only [r0,station,mul_neg_of_pos_of_neg (show 0 < m by linarith) neg,
      mul_neg_of_neg_of_pos (show 1-2*a < 0 by linarith) (show 0 < W by linarith)]
  linarith only [big,station,prod,gain,cs,mul_le_mul_of_nonneg_right mc kp,
    mul_le_mul_of_nonneg_left hw (show 0 ≤ a by linarith),
    sq_nonneg (G-2/3*(1-a)),sq_nonneg (a-0.675)]
#print axioms packed
#print axioms stationary
end DoubleStep
