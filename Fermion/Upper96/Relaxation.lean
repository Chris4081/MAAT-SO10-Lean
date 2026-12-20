import Upper96.Adaptive

noncomputable section
namespace MAAT.Fock.Cap
set_option maxHeartbeats 3200000

/-- An optimal Young weight for a pair of positive sector masses. -/
theorem young_min (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∃ r : ℝ, 0 < r ∧ r^2*a=12*b ∧
      (r*a+12/r*b)^2=48*a*b ∧
      ∀ u : ℝ, 0 < u → r*a+12/r*b ≤ u*a+12/u*b := by
  let r := Real.sqrt (12*b/a)
  have hr : 0 < r := by unfold r; positivity
  have eq : r^2*a=12*b := by
    rw [show r^2=12*b/a from Real.sq_sqrt (by positivity),div_mul_cancel₀ _ ha.ne']
  have e : 12/r*b=r*a := by field_simp; linarith only [eq]
  refine ⟨r,hr,eq,?_,?_⟩
  · rw [e]
    linarith only [congrArg (fun t : ℝ => t*a) eq]
  · intro u hu
    rw [e]
    field_simp
    linarith only [mul_nonneg ha.le (sq_nonneg (u-r)),eq]

/-- These conditions retain selected scalar consequences only. No state is asserted. -/
def relaxed (a b c d e x y z M Z G R W V J μ : ℝ) : Prop :=
  0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ 0 ≤ e ∧
  a+b+c+d+e=1 ∧ 4*a+3*b+2*c+d=8/3 ∧
  x^2 ≤ 4*a*e ∧ y^2 ≤ 4*b*d ∧ 3*z^2 ≤ 4*c^2 ∧ M=(x+y+z)^2 ∧
  0 ≤ Z ∧ 0 ≤ G ∧ W=M+Z+G ∧ R=Z+2*G ∧ R ≤ 4/9 ∧
  5*Z ≤ 36*(b+d)*(1-b-d) ∧ 20*Z ≤ 9*(2-4/3+1.5*b+2.5*d)^2 ∧
  27*W ≤ 39 ∧
  V=16/81*((4-8/3)^2*a+(3-8/3)^2*b+(2-8/3)^2*c+(1-8/3)^2*d+(0-8/3)^2*e) ∧
  J=(32*W-4*R)/9 ∧ 0 < V ∧ J ≤ 4*W ∧ 0 < μ ∧ μ*V=56/27*W-J/2 ∧
  2/27*W ≤ μ*V

theorem scalar_obstruction :
    relaxed (4/9) (1/18) (11/36) (1/9) (1/12) (384/1000) (156/1000) (35/100)
      (7921/10000) (8/25) (479/10000) (2079/5000) (29/25) (88/243) (44321/11250)
      (264933/220000) ∧
    ((29/25:ℝ)+58/27)/36=2233/24300 ∧ (89/972:ℝ)<2233/24300 := by
  norm_num [relaxed]

end MAAT.Fock.Cap
