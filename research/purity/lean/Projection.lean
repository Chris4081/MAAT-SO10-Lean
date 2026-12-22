import Closure
noncomputable section
namespace VZero
set_option maxHeartbeats 5500000
-- W is the full exterior square. The sector data in Split refer only to W-v².
theorem projected (cover : Cover) (W D m v y M V R p b d c : ℝ)
    (s : Split (W-v^2) D b d c) (mix : Mixture m y D)
    (large : 31/27 ≤ W → 2.36 < 8/3-D)
    (block : W=m^2+v^2+y^2) (hm : 0 ≤ m) (hy : 0 ≤ y)
    (del : v^2+2*y^2 ≤ (4/3+D)^2/4)
    (identity : 12*(W-31/27)=16*D+6*v^2-(M+6*V+6*R)) (scale : 972*p=58+27*W) :
    W-v^2 ≤ 31/27 ∧ 16*D ≤ M+6*V+6*R+6*v^2 ∧ 972*p ≤ 89+27*v^2 ∧
    (v=0 → p ≤ 89/972) ∧ (91/972 ≤ p → 2/27 ≤ v^2) ∧
    (1/50 ≤ D → W-v^2 < 31/27) := by
  have hh : 31/27 ≤ W-v^2 → 2.36 < 8/3-D := by
    intro h
    exact large (by linarith [sq_nonneg v])
  obtain ⟨de,pb,strict⟩ := zero_all cover (W-v^2) D m y M V (R+v^2) (p-v^2/36) b d c s hh mix
    (by linarith only [block]) hm hy (by linarith only [del,sq_nonneg v])
    (by linarith only [identity]) (by linarith only [scale])
  refine ⟨by linarith only [scale,pb], by linarith only [de], by linarith only [pb], ?_, ?_, strict⟩
  · intro h
    rw [h] at pb
    linarith only [pb]
  · intro h
    linarith only [pb,h]
#print axioms projected
end VZero
