import MAATSO10.SixGeometry
import MAATSO10.SeventhScalar

/-! The two orthogonal projections of U and the three occupation masses.
The use of a scaled vector in Bessel's inequality includes the zero residual. -/
noncomputable section
namespace MAAT.Cone
open Heavy Channels
open scoped Matrix
set_option maxHeartbeats 1500000

def s₂ (Z : Four) := weight2 Z / 4
def s₁ (Z : Four) := interior Z - 2*s₂ Z
def s₀ (Z : Four) := N Z - s₁ Z - s₂ Z
def proj (Z x : Four) := 2*dot (U Z) x

lemma proj_invariant {g : Rotation} (hg : g*gᵀ = 1) (Z x : Four) :
    proj (changeAxes g Z) (changeAxes g x) = proj Z x := by
  have inv (t : ℝ) : C (changeAxes g Z+t • changeAxes g x) = C (Z+t • x) := by
    rw [← change_scale,← change_add,oC _ hg]
  have e1 := inv 1
  have e2 := inv (-1)
  rw [cubicTaylor,cubicTaylor,oC _ hg,oC _ hg] at e1 e2
  rw [proj,proj,U_derivative,U_derivative,cubic_derivative,cubic_derivative]
  linarith only [e1,e2]

lemma proj_eq (Z : Four) : 3*proj Z unitBlade = cubicCurv Z := by
  rw [proj,U_derivative,cubic_derivative,cubicCurv,A0]
  ring

lemma proj_bound (Z : Four) : |proj Z unitBlade| ≤ s₂ Z := by
  have h := trace_bound Z
  have he := proj_eq Z
  unfold cubicCurv at he
  unfold s₂
  rw [abs_le] at h ⊢
  constructor <;> linarith only [h,he]

theorem two_projections (Z x : Four) (hx : N x = 1) (hz : dot x Z = 0) :
    (C Z)^2 + N Z*(proj Z x)^2 ≤ 4*N Z*N (U Z) := by
  let V := U Z - dot (U Z) x • x
  have hv : N V = N (U Z) - (dot (U Z) x)^2 := by
    unfold V
    rw [n_sub,N_scale,hx,dot_right]
    ring
  have ha : dot V Z = C Z/2 := by
    unfold V
    rw [dot_sub,dot_smul,hz,U_euler]
    ring
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ V Z
  change (dot V Z)^2 ≤ _ at h
  rw [ha,← N_coords,← N_coords,hv] at h
  unfold proj
  linarith only [h]

lemma mass_split (Z : Four) : N Z = s₀ Z + s₁ Z + s₂ Z := by
  unfold s₀
  ring

lemma single_mass {Z : Four} (h : AngularOnly Z) : 0 ≤ s₁ Z := by
  unfold s₁ s₂
  linarith only [interior_lower h]

lemma zero_mass (Z : Four) : 0 ≤ s₀ Z := by
  have h : weighted Z tags ≤ S (fun a b c d => e Z a b c d ^ 2) + weighted Z countPairs := by
    simp only [weighted,S,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
      Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun d _ => ?_
    have he : tags a b c d ≤ 1 + countPairs a b c d := by
      by_cases ha : inside a <;> by_cases hb : inside b <;>
        by_cases hc : inside c <;> by_cases hd : inside d <;>
        norm_num [tags,tag,countPairs,wtPair,core,ha,hb,hc,hd]
    simpa only [add_mul,one_mul] using mul_le_mul_of_nonneg_right he (sq_nonneg (e Z a b c d))
  rw [weighted_tags,norm_ordered,weighted_count] at h
  unfold s₀ s₁ s₂
  linarith only [h]

lemma sector_D {Z : Four} (ha : AngularOnly Z) (hz : Z first = 0) (r : ℝ) :
    D (r • unitBlade+Z) = D Z+r^2*(8*s₀ Z+6*s₁ Z+4*s₂ Z) := by
  rw [D_split ha hz]
  unfold s₀ s₁
  ring

/-- Eliminate the odd term of the quadratic W(t e + Z) at t = -4r/3.
This is the weighted Young bound without a component expansion of the wedge. -/
theorem young_wedge {Z : Four} (ha : AngularOnly Z) (hz : Z first = 0) (r : ℝ) :
    wedgeSq (r • unitBlade+Z) ≤ 7/3*(4*r^2*s₀ Z)+7/4*wedgeSq Z := by
  obtain ⟨k,hk⟩ := P_split hz
  have h (t : ℝ) :
      wedgeSq (t • unitBlade+Z) = 4*t^2*s₀ Z-t*k+wedgeSq Z := by
    have e := hk t 1
    rw [one_smul,exterior_identity,D_split ha hz,exterior_identity,quartCurv] at e
    unfold s₀ s₁ s₂
    linarith only [e]
  have hn := exterior_nonneg ((-4*r/3) • unitBlade+Z)
  rw [h] at hn ⊢
  linarith only [hn]

theorem projected_gradient (Z : Four) : 56*N (U Z) ≤ 85*D Z := by
  have hn : 0 ≤ J5940 Z := by unfold J5940 squaredProjection; positivity
  exact Seventh.ubound _ _ _ _ _ _ _ hn (P_channels Z) (U_channels Z)
    (exterior_channel Z) (exterior_identity Z) (wedge_three_quarters Z)

end MAAT.Cone
