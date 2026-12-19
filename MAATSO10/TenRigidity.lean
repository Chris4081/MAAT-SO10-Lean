import MAATSO10.TenResult

/-! Further restrictions on the equality set in an adapted frame.
The factor r² is retained so that the zero field is covered too. -/
noncomputable section
namespace MAAT.Cone
open Heavy
set_option maxHeartbeats 3200000

theorem sector_rigidity {X : Four} (hx : Nearest 1 X (X₀ 1)) {t : ℝ}
    (lo : -1 < t) (hi : t < 1)
    (h : 4*(1+t)*wedgeSq X = (7-t)*(D X-4*(1-t^2)*(X first)^2*(N X-(X first)^2))) :
    let r := X first
    let Z := X-r • unitBlade
    r^2*s₂ Z = (1-t)*r^2*N Z ∧
    r^2*|proj Z unitBlade| ≤ (1-t)*r^2*N Z ∧
    D Z = t*(3-t)*(1+t)*r^2*N Z ∧
    5*t*(3-t)*(1+t)*r^2*N Z ≤ 12*(N Z)^2 := by
  let r := X first
  let Z := X-r • unitBlade
  have data : ScaleData X r (N Z) (s₀ Z) (s₁ Z) (pairing Z r) (rayX Z r) := scale_frame hx
  have hq : N Z = N X-(X first)^2 := data.split
  rw [← hq] at h
  obtain ⟨hu,hv,_,hd⟩ := data.rigidity lo hi h
  have mass : r^2*s₂ Z = (1-t)*r^2*N Z := by
    linarith only [hu,hv,congrArg (fun x => r^2*x) (mass_split Z)]
  have he := data.dscale 0
  rw [show rayX Z r 0 = Z by simp [rayX]] at he
  unfold matchScale at hd
  have dz : D Z = t*(3-t)*(1+t)*r^2*N Z := by linarith only [he,hd,hu,hv]
  refine ⟨mass,(mul_le_mul_of_nonneg_left (proj_bound Z) (sq_nonneg r)).trans_eq mass,dz,?_⟩
  change 5*t*(3-t)*(1+t)*r^2*N Z ≤ 12*(N Z)^2
  linarith only [defect_cap Z,dz]

end MAAT.Cone
