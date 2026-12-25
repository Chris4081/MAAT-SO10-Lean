import Proj90.Adaptive

/-! Affine interpolation in the common angular parameter. Both the
coefficient of the middle product and the radical majorants now vary. -/
noncomputable section
namespace Proj90
open Proj91
set_option maxHeartbeats 3200000
theorem chord (q g z s t i j S δ H a b p r u : ℝ)
    (hz : 0 ≤ z) (hu : z ≤ 1/3) (za : a ≤ z) (zb : z ≤ b)
    (norm : s^2+t^2 = 1) (ip : i^2 ≤ 1/2) (cap : i^2+j^2 ≤ 3/2)
    (pr : q ≤ (Real.sqrt z + Real.sqrt (4-3*z))/2*s^2 + Real.sqrt (1-2*z)*t^2)
    (cf : g^2 ≤ (i*s+j*t)^2)
    (ab : a < b) (pp : 0 < p) (rp : 0 < r) (up : 0 < u) (sa : 0 ≤ S-δ*a) (sb : 0 ≤ S-δ*b)
    (ha : check (top p r a) (other u a) (S-δ*a) H)
    (hb : check (top p r b) (other u b) (S-δ*b) H) :
    q + (S-δ*z)*g^2 ≤ H := by
  have kt : (Real.sqrt z+Real.sqrt (4-3*z))/2 ≤ top p r z := by
    unfold top
    linarith only [tangent_bound p z pp hz, tangent_bound r (4-3*z) rp (by linarith only [hu])]
  have bt : Real.sqrt (1-2*z) ≤ other u z :=
    tangent_bound u _ up (by linarith only [hu])
  have qq : q ≤ top p r z*s^2 + other u z*t^2 :=
    pr.trans (add_le_add (mul_le_mul_of_nonneg_right kt (sq_nonneg s))
      (mul_le_mul_of_nonneg_right bt (sq_nonneg t)))
  let f := fun w => top p r w*s^2 + other u w*t^2 + (S-δ*w)*g^2
  have here (w : ℝ) (sp : 0 ≤ S-δ*w) (c : check (top p r w) (other u w) (S-δ*w) H) : f w ≤ H :=
    Joint91.weighted _ _ _ _ _ _ _ _ _ _ _ _ norm ip cap le_rfl cf
      le_rfl le_rfl c.1 c.2.1 sp c.2.2
  have interpol : (b-a)*f z = (b-z)*f a + (z-a)*f b := by
    unfold f top other tangent
    ring
  suffices v : f z ≤ H from (add_le_add qq (le_refl ((S-δ*z)*g^2))).trans v
  apply le_of_mul_le_mul_left _ (sub_pos.mpr ab)
  rw [interpol]
  linarith only [mul_le_mul_of_nonneg_left (here a sa ha) (sub_nonneg.mpr zb),
    mul_le_mul_of_nonneg_left (here b sb hb) (sub_nonneg.mpr za)]

end Proj90
#print axioms Proj90.chord
