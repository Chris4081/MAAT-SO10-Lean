import Joint.Dual

/-! Simultaneous tangents for the common parameter of the C² and CF effects.
A bound for the weighted quadratic form at both ends of a z-interval
interpolates because the two majorants are affine in the very same z.
The selection of the rational centers is exploratory. -/
noncomputable section
namespace Proj91
open BFProj
set_option maxHeartbeats 3200000

def tangent (r u : ℝ) := (u + r^2) / (2*r)
def top (p r z : ℝ) := (tangent p z + tangent r (4-3*z))/2
def other (u z : ℝ) := tangent u (1-2*z)

lemma tangent_bound (r u : ℝ) (hr : 0 < r) (hu : 0 ≤ u) :
    Real.sqrt u ≤ tangent r u := by
  apply (le_div_iff₀ (show 0 < 2*r by positivity)).mpr
  linarith only [sq_nonneg (Real.sqrt u - r),Real.sq_sqrt hu]

def check (K B σ H : ℝ) : Prop :=
  B ≤ K ∧ K < H ∧ σ*((H-B)/2+(H-K)) ≤ (H-K)*(H-B)

theorem chord (q g z s t i j σ H a b p r u : ℝ)
    (hz : 0 ≤ z) (hu : z ≤ 1/3) (za : a ≤ z) (zb : z ≤ b)
    (norm : s^2+t^2 = 1) (ip : i^2 ≤ 1/2) (cap : i^2+j^2 ≤ 3/2)
    (pr : q ≤ (Real.sqrt z + Real.sqrt (4-3*z))/2*s^2 + Real.sqrt (1-2*z)*t^2)
    (cf : g^2 ≤ (i*s+j*t)^2)
    (ab : a < b) (pp : 0 < p) (rp : 0 < r) (up : 0 < u) (sp : 0 ≤ σ)
    (ha : check (top p r a) (other u a) σ H)
    (hb : check (top p r b) (other u b) σ H) :
    q + σ*g^2 ≤ H := by
  have kt : (Real.sqrt z+Real.sqrt (4-3*z))/2 ≤ top p r z := by
    unfold top
    linarith only [tangent_bound p z pp hz, tangent_bound r (4-3*z) rp (by linarith only [hu])]
  have bt : Real.sqrt (1-2*z) ≤ other u z :=
    tangent_bound u _ up (by linarith only [hu])
  have qq : q ≤ top p r z*s^2 + other u z*t^2 :=
    pr.trans (add_le_add (mul_le_mul_of_nonneg_right kt (sq_nonneg s))
      (mul_le_mul_of_nonneg_right bt (sq_nonneg t)))
  let f := fun w => top p r w*s^2 + other u w*t^2 + σ*g^2
  have here (w : ℝ) (c : check (top p r w) (other u w) σ H) : f w ≤ H :=
    Joint91.weighted _ _ _ _ _ _ _ _ _ _ _ _ norm ip cap le_rfl cf
      le_rfl le_rfl c.1 c.2.1 sp c.2.2
  have interpol : (b-a)*f z = (b-z)*f a + (z-a)*f b := by
    unfold f top other tangent
    ring
  suffices v : f z ≤ H from (add_le_add qq (le_refl (σ*g^2))).trans v
  apply le_of_mul_le_mul_left _ (sub_pos.mpr ab)
  rw [interpol]
  linarith only [mul_le_mul_of_nonneg_left (here a ha) (sub_nonneg.mpr zb),
    mul_le_mul_of_nonneg_left (here b hb) (sub_nonneg.mpr za)]

end Proj91
#print axioms Proj91.chord
