import Mathlib
/-! Global projective bound once the angular comparison is available. -/
namespace PCT
open Real

lemma sin_increment (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ π/2) :
    sin y - sin x ≤ sin (y-x) := by
  have hn := sin_nonneg_of_nonneg_of_le_pi hx (by linarith)
  have hd := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hxy) (by linarith)
  have h1 := mul_le_mul_of_nonneg_left (cos_le_one x) hd
  have h2 := mul_le_mul_of_nonneg_left (cos_le_one (y-x)) hn
  have e := sin_add (y-x) x
  rw [sub_add_cancel] at e
  nlinarith only [h1,h2,e]

/-- At fixed endpoints the loss is bounded by the sine of the projective angle. -/
theorem projective (x y θ : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ π/2)
    (ht : θ ≤ π/2) (ha : y-x ≤ 2*θ) :
    sin y - sin x ≤ 2*sin θ := by
  let t := (y-x)/2
  have ht0 : 0 ≤ t := by unfold t; linarith
  have hle : t ≤ θ := by unfold t; linarith
  have hm := sin_le_sin_of_le_of_le_pi_div_two (by linarith : -(π/2) ≤ t) ht hle
  apply (sin_increment x y hx hxy hy).trans
  rw [show y-x=2*t by unfold t; ring, sin_two_mul]
  have hpos := sin_nonneg_of_nonneg_of_le_pi ht0 (by linarith)
  nlinarith only [hm,mul_le_mul_of_nonneg_left (cos_le_one t) hpos]

theorem pf_gap (x y θ C : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ π/2)
    (ht : θ ≤ π/2) (ha : y-x ≤ 2*θ) (hc : 0 ≤ C) (hC : 27*C^2 = 4) :
    27*(C*sin y-C*sin x)^2 ≤ 16*(1-cos θ^2) := by
  have hu := mul_le_mul_of_nonneg_left (projective x y θ hx hxy hy ht ha) hc
  have hl := mul_le_mul_of_nonneg_left
    (sin_le_sin_of_le_of_le_pi_div_two (by linarith : -(π/2) ≤ x) hy hxy) hc
  rw [mul_sub] at hu
  have h1 := pow_le_pow_left₀ (sub_nonneg.mpr hl) hu 2
  have e := sin_sq_add_cos_sq θ
  nlinarith only [h1,congrArg (fun z : ℝ => z * sin θ^2) hC,e]

end PCT
