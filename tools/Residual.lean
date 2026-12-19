import MAATSO10
/-! Standalone check using only the public library import. Quantitative version
of the equality obstruction, with the original nearest-frame hypotheses. -/
noncomputable section
namespace MAAT.Residual
open Heavy Channels Cone
set_option maxHeartbeats 850000

theorem gradient (Z : Four) : 56*N (U Z) ≤ 85*D Z := by
  have hn : 0 ≤ J5940 Z := by unfold J5940 squaredProjection; positivity
  linarith only [hn,U_channels Z,D_channels Z,exterior_channel Z,wedge_three_quarters Z]

theorem cubic (Z : Four) : 14*(C Z)^2 ≤ 85*N Z*D Z := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (U Z) Z
  change (dot (U Z) Z)^2 ≤ _ at h
  rw [U_euler,← N_coords,← N_coords] at h
  linarith only [h,mul_le_mul_of_nonneg_right (gradient Z) (nn Z)]

theorem quantitative {Z : Four} {r : ℝ} (hr : 0 ≤ r)
    (ha : AngularOnly Z) (hz : Z first = 0) :
    7*(max 0 (|C (r • unitBlade + Z)|-3*r*N Z))^2 ≤
      85*N Z*(P (r • unitBlade + Z)-8*r^2*N Z) := by
  have hc := C_split Z r 1
  rw [one_smul,one_pow,one_mul,one_pow,one_mul] at hc
  have h1 : max 0 (|C (r • unitBlade + Z)|-3*r*N Z) ≤ |C Z| := by
    refine max_le (abs_nonneg _) (sub_le_iff_le_add.mpr ?_)
    rw [hc]
    apply le_trans (abs_add_le _ _)
    rw [abs_mul,abs_of_nonneg hr]
    linarith only [mul_le_mul_of_nonneg_left (curvature_floor ha).2 hr]
  have h2 := pow_le_pow_left₀ (le_max_left _ _) h1 2
  rw [sq_abs] at h2
  linarith only [h2,cubic Z,mul_le_mul_of_nonneg_left (floor_remainder ha hz r) (nn Z)]

end MAAT.Residual

#check MAAT.Residual.quantitative
#print axioms MAAT.Residual.gradient
#print axioms MAAT.Residual.cubic
#print axioms MAAT.Residual.quantitative
