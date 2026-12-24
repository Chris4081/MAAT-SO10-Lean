import Global.Support

/-! A sharper four-axis cutoff using five rational support lines.
    On each interval the square of the affine upper bound for M,
    plus v²/2, is bounded by the secant between the endpoints. -/
noncomputable section
namespace FourCut
open Fock16 Purity16
set_option maxHeartbeats 2600000

theorem tight_lower (x : Space) (hx : grade 4 x) (unit : ‖x‖^2 = 1)
    (lo : 2.5958 ≤ occupation x) : CPair.wt (CPair.coeff x) < 34/27 := by
  obtain ⟨hl,_,_,w,q,_,_⟩ := four x hx unit
  have hm : 0 ≤ M x := norm_nonneg _
  have hv : 0 ≤ Vout x := Real.sqrt_nonneg _
  have p : Vout x ^ 2 + 2 * Yout x ^ 2 ≤ 0.7021^2 := by
    linarith only [q,mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hl),lo]
  have hi : Vout x ≤ 0.7021 := by
    apply le_of_sq_le_sq _ (by norm_num)
    linarith only [p,sq_nonneg (Yout x)]
  rcases le_or_gt (Vout x) 0.4426 with h1|h1
  · have s : M x + 0.1127 * Vout x ≤ 1.87043401 - 0.33289207 * occupation x := by
      apply line x hx unit <;> norm_num
    have d := pow_le_pow_left₀ hm (show M x ≤ 1.87043401-0.33289207*2.5958-0.1127*Vout x by
      linarith only [s,lo]) 2
    linarith only [p,w,d,hv,h1,mul_nonneg hv (sub_nonneg.mpr h1)]
  rcases le_or_gt (Vout x) 0.5098 with h2|h2
  · have s : M x + 0.2511 * Vout x ≤ 2.15234950 - 0.41788506 * occupation x := by
      apply line x hx unit <;> norm_num
    have d := pow_le_pow_left₀ hm (show M x ≤ 2.15234950-0.41788506*2.5958-0.2511*Vout x by
      linarith only [s,lo]) 2
    linarith only [p,w,d,h1,h2,mul_nonneg (sub_nonneg.mpr h1.le) (sub_nonneg.mpr h2)]
  rcases le_or_gt (Vout x) 0.52075 with h3|h3
  · have s : M x + 0.2746 * Vout x ≤ 2.20102453 - 0.43202051 * occupation x := by
      apply line x hx unit <;> norm_num
    have d := pow_le_pow_left₀ hm (show M x ≤ 2.20102453-0.43202051*2.5958-0.2746*Vout x by
      linarith only [s,lo]) 2
    linarith only [p,w,d,h2,h3,mul_nonneg (sub_nonneg.mpr h2.le) (sub_nonneg.mpr h3)]
  rcases le_or_gt (Vout x) 0.55 with h4|h4
  · have s : M x + 0.289 * Vout x ≤ 2.23079856 - 0.44060189 * occupation x := by
      apply line x hx unit <;> norm_num
    have d := pow_le_pow_left₀ hm (show M x ≤ 2.23079856-0.44060189*2.5958-0.289*Vout x by
      linarith only [s,lo]) 2
    linarith only [p,w,d,h3,h4,mul_nonneg (sub_nonneg.mpr h3.le) (sub_nonneg.mpr h4)]
  have s : M x + 0.3598 * Vout x ≤ 2.37638341 - 0.48191920 * occupation x := by
    apply line x hx unit <;> norm_num
  have d := pow_le_pow_left₀ hm (show M x ≤ 2.37638341-0.48191920*2.5958-0.3598*Vout x by
    linarith only [s,lo]) 2
  linarith only [p,w,d,h4,hi,mul_nonneg (sub_nonneg.mpr h4.le) (sub_nonneg.mpr hi)]

theorem tight (x : Space) (hx : grade 4 x) (unit : ‖x‖^2 = 1)
    (lo : 2.597 ≤ occupation x) : CPair.wt (CPair.coeff x) < 34/27 :=
  tight_lower x hx unit (by linarith only [lo])

#print axioms tight_lower
#print axioms tight
end FourCut
