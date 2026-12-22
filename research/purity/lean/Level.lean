import Occupations
import Eighth
noncomputable section
namespace VZero
set_option maxHeartbeats 6200000

def Axis (W t : ℝ) : Prop :=
  ∃ R P c G : ℝ, W-R ≤ 4*(1-t)*(t+G) ∧ 6*G^2 ≤ 4*t^2-P ∧
    2*c ≤ P + 56/27 - 16*(1-t)^2/9 ∧
    4*(0.30*W+0.70*R) ≤ 3*(52/27-0.7*(8*t-2*c)+0.49*(4*t^2-P))

theorem level (W a b c d e f g h i j : ℝ)
    (ord : b ≤ a ∧ c ≤ b ∧ d ≤ c ∧ e ≤ d ∧ f ≤ e ∧ g ≤ f ∧ h ≤ g ∧ i ≤ h ∧ j ≤ i)
    (tr : a+b+c+d+e+f+g+h+i+j=4)
    (sqtr : a^2+b^2+c^2+d^2+e^2+f^2+g^2+h^2+i^2+j^2=56/27)
    (h1 : a ≤ 1) (hw : 31/27 ≤ W) (axis : Axis W a) (low : 0 ≤ j)
    (data : ∃ R x : ℝ, W-R ≤ 6*j*(1-j) ∧ R ≤ (1-j)^2 ∧ Eighth W j h R ∧
      a-j ≤ x ∧ R ≤ 4*x*(1-j-x)) : 2.36 < a+b+c+d := by
  obtain ⟨o1,o2,o3,o4,o5,o6,o7,o8,o9⟩ := ord
  obtain ⟨R,x,floor,cap,cut,ax,proj⟩ := data
  have am : a ≤ 0.756 := by
    obtain ⟨r,P,k,G,prod,gain,cs,scaled⟩ := axis
    by_contra! big
    linarith only [big,hw,prod,gain,cs,scaled,sq_nonneg (G-40*(1-a)/27),mul_nonneg (sub_nonneg.mpr big.le) (sub_nonneg.mpr h1)]
  have jm : 0.038 ≤ j := by
    by_contra! bad
    linarith only [hw,floor,cap,bad,sq_nonneg (j-0.038)]
  have aj : a ≤ 0.555+2.25*j := by
    by_contra! bad
    have d1 : 0 ≤ x-(0.555+1.25*j) := by linarith
    linarith only [hw,floor,proj,d1,mul_nonneg low d1,
      sq_nonneg (x-(0.555+1.25*j)),sq_nonneg (j-323/3450)]
  have th := eighth_cut W j h R hw jm floor cut
  by_contra! bad
  have z := spectrum a b c d e f g h i j tr (sub_nonneg.mpr o1) (sub_nonneg.mpr o2)
    (sub_nonneg.mpr o3) (sub_nonneg.mpr o4) (sub_nonneg.mpr o5) (sub_nonneg.mpr o6)
    (sub_nonneg.mpr o7) (sub_nonneg.mpr o8) (sub_nonneg.mpr o9)
    (by linarith only [am]) (by linarith only [jm]) (by linarith only [bad])
    (by linarith only [aj]) (by linarith only [th])
  linarith only [z,sqtr]
#print axioms level
end VZero
