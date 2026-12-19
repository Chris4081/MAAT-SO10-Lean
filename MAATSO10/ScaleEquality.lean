import MAATSO10.ScaleOptimum

/-! Equality in the scale family forces a second exterior zero and two
stationarity conditions. No division by the mass of either summand. -/
noncomputable section
namespace MAAT.Cone.ScaleData
set_option maxHeartbeats 3200000
variable {X : Four} {r q u v b : ℝ} {Y : ℝ → Four} (s : ScaleData X r q u v b Y)

lemma linear_zero {a b : ℝ} (h : ∀ x : ℝ, 0 ≤ a*(x*x)+b*x+0) : b = 0 := by
  have p := discrim_le_zero h
  unfold discrim at p
  apply sq_eq_zero_iff.mp
  linarith only [p,sq_nonneg b]

include s

theorem equality {t : ℝ} (lo : -1 < t) (hi : t < 1) :
    4*(1+t)*wedgeSq X = (7-t)*(D X-4*(1-t^2)*r^2*q) ↔
      4*wedgeSq (Y t) = 3*D (Y t) ∧ wedgeSq (Y ((t-3)/4)) = 0 ∧ r^2*v = 0 := by
  have d := s.defect t
  rw [show 6*(7-t)*(1-t^2)*r^2*v = 6*(7-t)*(1-t^2)*(r^2*v) by ring] at d
  constructor
  · intro h
    have a : 0 < 7-t := by linarith
    have c : 0 < 16*(1-t) := by linarith
    have f : 0 < 6*(7-t)*(1-t^2) := by
      have l : 0 < 1-t^2 := by linarith only [mul_pos (sub_pos.mpr hi) (sub_pos.mpr lo)]
      positivity
    have x := mul_nonneg a.le (sub_nonneg.mpr (wedge_three_quarters (Y t)))
    have y := mul_nonneg c.le (exterior_nonneg (Y ((t-3)/4)))
    have z := mul_nonneg f.le (mul_nonneg (sq_nonneg r) s.singleSector)
    refine ⟨?_,?_,?_⟩
    · apply mul_left_cancel₀ a.ne'
      linarith only [d,h,x,y,z]
    · apply mul_left_cancel₀ c.ne'
      linarith only [d,h,x,y,z]
    · apply mul_left_cancel₀ f.ne'
      linarith only [d,h,x,y,z]
  · rintro ⟨h,k,l⟩
    rw [h,k,l] at d
    linarith only [d]

theorem rigidity {t : ℝ} (lo : -1 < t) (hi : t < 1)
    (h : 4*(1+t)*wedgeSq X = (7-t)*(D X-4*(1-t^2)*r^2*q)) :
    r^2*u = t*r^2*q ∧ r^2*v = 0 ∧
    wedgeSq X = bestScale (r^2*q) t ∧ D X = matchScale (r^2*q) t := by
  obtain ⟨e,z,f⟩ := (s.equality lo hi).mp h
  have d1 : 4*b-2*(7-t)*r^2*u = 0 := by
    apply linear_zero (a := 4*r^2*u)
    intro x
    have y := exterior_nonneg (Y ((t-3)/4+x))
    rw [s.wscale] at y z
    linarith only [z,y]
  have d2 : 6*t*r^2*(4*q+4*u+2*v)-16*b+32*(1-t)*r^2*u = 0 := by
    apply linear_zero (a := 3*r^2*(4*q+4*u+2*v)-16*r^2*u)
    intro x
    have y := wedge_three_quarters (Y (t+x))
    rw [s.wscale,s.dscale] at y e
    linarith only [e,y]
  have hu : r^2*u = t*r^2*q := by
    linarith only [d2,d1,congrArg (fun y => t*y) f]
  have eq : wedgeSq X = bestScale (r^2*q) t := by
    rw [s.wscale] at z
    unfold bestScale
    linarith only [z,congrArg (fun x => (t-7)*x) d1,congrArg (fun x => (7-t)^2*x) hu]
  refine ⟨hu,f,eq,?_⟩
  apply mul_left_cancel₀ (show 7-t ≠ 0 by linarith)
  rw [eq] at h
  linarith only [h,optimal_gap (r^2*q) t t]

end MAAT.Cone.ScaleData
