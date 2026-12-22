import Frame
import Spectral
import Positive
import Bound91
import Mathlib.Tactic.NormNum
noncomputable section
namespace VPositive
open Module PositiveCap SharedR
set_option maxHeartbeats 6500000
variable {E J G K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup J] [NormedAddCommGroup G] [NormedAddCommGroup K]

theorem rows_frame (dim : finrank ℂ E = 4) (Q : E →ₗ[ℂ] E →ₗ[ℂ] ℂ)
    (skew : ∀ x y, Q x y = -Q y x) (L : E → G) (p : G → G → ℂ)
    (repr : ∀ i j, Q i j = p (L i) (L j))
    (W : J → G → K) (cap : ∀ a b, ‖W a b‖ ≤ ‖a‖*‖b‖) (top : ∀ a b, ‖p a b‖ ≤ ‖a‖*‖b‖) :
    ∃ B : OrthonormalBasis (Fin 4) ℂ E,
    let F : Rows G := ⟨L (B 0), L (B 1), L (B 2), L (B 3)⟩
    paired p F ∧ ∀ j : Rows J, mass j = 1 →
      ∃ r : ℝ, 0 ≤ r ∧ 2*r ≤ mass F ∧ 2*r^2+sqWedge p F ≤ (mass F)^2 ∧
        product W j F ≤ mass F+r := by
  obtain ⟨B,h⟩ := frame dim Q skew
  simp only [repr] at h
  exact ⟨B,h,fun j hu => joint_rows W p cap top j _ hu h⟩

-- An obstruction for the channel constraints only, with no spectral input on T.
theorem gap_91 : Coupled 1.225128 2.52 ∧ 91 < 58+27*(1.225128 : ℝ) := by
  refine ⟨?_,by norm_num⟩
  refine ⟨0.3125,0.21,0.25,0.14,0.082,0.0055,0.198,1,1.22,0.32,0.328,
    0.062,0.067,0.45,0.898,0.568,0.31,0.06,0.07,0.14,?_⟩
  norm_num [Common]
theorem fromCoupled (W a b c d e f g h i j P : ℝ)
    (ord : b ≤ a ∧ c ≤ b ∧ d ≤ c ∧ e ≤ d ∧ f ≤ e ∧ g ≤ f ∧ h ≤ g ∧ i ≤ h ∧ j ≤ i)
    (tr : a+b+c+d+e+f+g+h+i+j=4)
    (sqtr : a^2+b^2+c^2+d^2+e^2+f^2+g^2+h^2+i^2+j^2=56/27)
    (hh : High W a) (ll : Low W j)
    (common : ∃ R : ℝ, W-R ≤ 6*j*(1-j) ∧ PositiveCap.First W j h R ∧ PositiveCap.Second W j h R ∧ PositiveCap.Nested W j h f R)
    (h3 : Top3 W (a+b+c) P) (u3 : Delete3 a b c P)
    (coupled : Coupled W (a+b+c+d)) :
    W < 56/45 ∧ (W+58/27)/36 < 458/4860 := by
  exact PositiveCap.scalar_cap W a b c d e f g h i j P ord tr sqtr hh ll common h3 u3 (toJoint _ _ coupled)
#print axioms rows_frame
#print axioms gap_91
#print axioms fromCoupled
end VPositive
