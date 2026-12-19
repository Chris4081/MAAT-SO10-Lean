import MAATSO10.CayleyAngular
/-! An explicit sufficient inequality on one sphere and the corresponding
two-field test. Neither statement assumes uniqueness of the competing orbit. -/
noncomputable section
namespace MAAT.Benchmark.Ray
open Heavy
set_option maxHeartbeats 850000

def Shape (y : Four) : Prop := |C y| ≤ 168 ∧ 7*|C y| - (C y)^2/48 ≤ P y

theorem equality_phi :
    N phi = 14 ∧ |C phi| = 168 ∧ 7*|C phi| - (C phi)^2/48 = P phi := by
  rw [phi_data.1,phi_data.2.1,phi_data.2.2.2]
  norm_num

theorem from_shape (y : Four) (hy : N y = 14) (hs : Shape y)
    (t : ℝ) (ht : 0 ≤ t) : Angular (t • y) := by
  refine ⟨t,|C y|/168,ht,by positivity,by linarith only [hs.1],?_,?_,?_⟩
  · rw [N_scale,hy]; ring
  · rw [C_scale,abs_mul,abs_of_nonneg (pow_nonneg ht 3)]; ring
  rw [P_scale]
  have hb := hs.2
  rw [← sq_abs (C y)] at hb
  linarith only [mul_le_mul_of_nonneg_left hb (pow_nonneg ht 4)]

theorem normalize (x : Four) (hx : x ≠ 0) :
    ∃ (y : Four) (t : ℝ), N y = 14 ∧ 0 < t ∧ x = t • y := by
  let t := Real.sqrt (N x/14)
  have hn := N_pos hx
  have ht : 0 < t := Real.sqrt_pos.mpr (by positivity)
  have he : t^2 = N x/14 := Real.sq_sqrt (by positivity)
  refine ⟨t⁻¹ • x,t,?_,ht,(smul_inv_smul₀ ht.ne' x).symm⟩
  rw [N_scale,inv_pow,he]
  field_simp

theorem sphere_sufficient (h : ∀ y : Four, N y = 14 → Shape y) : star = critical := by
  apply sufficient
  intro x
  by_cases hx : x = 0
  · rw [hx,← zero_smul ℝ phi]
    exact from_shape phi phi_data.1 (h _ phi_data.1) _ le_rfl
  obtain ⟨y,t,hy,ht,rfl⟩ := normalize x hx
  exact from_shape y hy (h _ hy) t ht.le

theorem sphere_obstruction (h : critical < star) :
    ∃ y : Four, N y = 14 ∧
      (168 < |C y| ∨ P y < 7*|C y| - (C y)^2/48) := by
  by_contra! h0
  apply h.ne'
  exact sphere_sufficient fun y hy => ⟨(h0 y hy).1,(h0 y hy).2⟩

theorem cayley_tie :
    ¬ Orbit 1 (X root) ∧ E critical (X root,best 6 3 critical (X root)) = 0 := by
  exact ⟨(zone_props (root_zone root_spec)).2,(attainment_Y critical critical_pos.le _).trans
    ((line_minimum root).2.mpr rfl)⟩

theorem global_cayley_iff : Minimum (E critical) (X root,best 6 3 critical (X root)) ↔
    star = critical := by
  have h := reference_threshold critical_pos.le
  have hh : E critical (X₀ 1,0) = 0 := zero_reference _ _ _ _ _ _ _
  unfold Minimum at h ⊢
  rw [cayley_tie.2,← hh,h]
  exact ⟨fun h => le_antisymm h critical_le_star,fun h => h.le⟩

lemma transverse_sign :
    0 < b - 2*K critical (14*root^2)*(168*root^3) := by
  have h := radius root_spec
  have hu : critical < 0.765 := critical_bounds.2.trans (by norm_num [hi])
  have hk := critical_pos
  have hb : K critical (14*root^2) ≤ 0.765/32 := by
    apply (div_le_iff₀ (by positivity : 0 < 8*((6:ℝ)^2+critical*(14*root^2)))).mpr
    linarith only [hu,mul_nonneg hk.le (sq_nonneg root)]
  have hr : 0 < root := by linarith [h.1]
  unfold b
  linarith only [mul_le_mul_of_nonneg_right hb (pow_nonneg hr.le 3),pow_le_pow_left₀ hr.le h.2.le 3]

theorem transverse {p c : ℝ} (hp : 168 ≤ p) (hc : c ≤ 36) (hs : p ≠ 168 ∨ c ≠ 36) :
    0 < a*root^2*(p-168) + root*(b - 2*K critical (14*root^2)*(168*root^3))*(36-c) := by
  have ha : 0 < a := by norm_num [a]
  have hr : 0 < root := lt_trans (by norm_num) (radius root_spec).1
  have hb := transverse_sign
  have hp0 := sub_nonneg.mpr hp
  have hc0 := sub_nonneg.mpr hc
  rcases hs with h|h
  · have := sub_pos.mpr (lt_of_le_of_ne hp (Ne.symm h))
    positivity
  · have := sub_pos.mpr (lt_of_le_of_ne hc h)
    positivity

end MAAT.Benchmark.Ray
