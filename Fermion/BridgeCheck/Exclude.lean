import BridgeCheck.Transfer
import BridgeCheck.Global
noncomputable section
namespace MAAT.Fock.Cap.AB
open MAAT.Cone MAAT.Heavy MAAT.Fock.Tail MAAT.Fock.Cut MAAT.Fock.Rigidity MAAT.Fermion MAAT.Bridge
set_option maxHeartbeats 3200000
/-- Analytic interface to the earlier transverse Hessian calculation.
    r is the tangent of the minimizing projective angle. These hypotheses
    are not inferred here from an arbitrary input four-form. -/
structure Transverse (w D r b s J : ℝ) : Prop where
  nr : 0 ≤ r
  ns : 0 ≤ s
  overlap : (1-D/2)^2*(1+r^2) ≤ 1
  base : b^2 ≤ 100/27
  refined : b^2 ≤ 8/3 + 28/27*(s*r)^2
  cs : J ≤ 1.55*b
  constraint : 2.64*s ≤ max (64/27) (32/27+b^2)+2*J*r+2*r^2
  energy : 9*(w-31/27)*(1+r^2)^2 ≤ r^2*(-16+26.4*(s*r)^2+38.4*s*r+
                 (64.8+18*J)*r+23.2*r^2)

theorem exclusion (X : Four) (n : N X=1) (p : p₁ X=7/54) (goal : 89/972 ≤ p₂ X)
    (small : budget (8/3-Cut.H X) (O X) ≤ 0.01)
    (l : Frame3) (c : Central) (coord : Coordinates X l c)
    {r b s J : ℝ} (t : Transverse (wedgeSq X) (witnessDist l c (N (A X)) (N (E X)) (O X)) r b s J) :
    r=0 ∧ p₂ X=89/972 := by
  have v := (bridge_transfer X n p goal small l c coord).2.2.2
  have cap : r ≤ 1/12 := by
    by_contra! h
    linarith only [t.overlap,mul_lt_mul_of_pos_right v (show 0 < 1+r^2 by positivity),
      h,sq_nonneg (r-1/12)]
  have w : 0 ≤ 9*(wedgeSq X-31/27) := by linarith only [p,(identities X n).2,goal]
  have z : r = 0 := by
    by_contra h
    have pr := lt_of_le_of_ne t.nr (Ne.symm h)
    have k := MAAT.Orbit.tube (f:= -16+26.4*(s*r)^2+38.4*s*r+(64.8+18*J)*r+23.2*r^2)
      pr cap t.ns t.base t.refined t.cs t.constraint le_rfl
    linarith only [t.energy,mul_lt_mul_of_pos_left k (pow_pos pr 2),
      mul_nonneg w (sq_nonneg (1+r^2)),pow_pos pr 2]
  have q := t.energy
  rw [z] at q
  exact ⟨z,by linarith only [q,goal,p,(identities X n).2]⟩

/-- This exposes why the local refinement alone cannot attack the new global cut. -/
theorem far (X : Four) (n : N X=1) (p : p₁ X=7/54)
    (h : 31/27+0.00475 < wedgeSq X) : 0.01 < budget (8/3-Cut.H X) (O X) := by
  by_contra! a
  exact (not_lt.mpr (local_energy X n p a)) h
end MAAT.Fock.Cap.AB
#print axioms MAAT.Fock.Cap.AB.exclusion
#print axioms MAAT.Fock.Cap.AB.far
