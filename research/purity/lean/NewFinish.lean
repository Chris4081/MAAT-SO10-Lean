import NewSupports
noncomputable section
namespace Sharper
open SharedR
set_option maxHeartbeats 6200000
theorem finish (W L P : ℝ) (hl : 2.5905 ≤ L) (hl' : L ≤ 4)
    (hp : P ≤ ((4-2.5905)^2/4)) (h : Top4 W L P) : W < 94/75 := by
  obtain ⟨m,v,hm,hv,hvp,w,zero,geom⟩ := h
  by_cases a : v ≤ 0.26
  · linarith only [w,zero,hp,pow_le_pow_left₀ hv a 2,
      pow_le_pow_left₀ (show 0 ≤ 6-L by linarith) (show 6-L ≤ 6-2.5905 by linarith) 2]
  have d : v ≤ 0.705 := by
    by_contra! big
    linarith only [hvp,hp,big,sq_nonneg (v-0.705)]
  by_cases b1 : v ≤ 0.453
  · have g := Sharper.support1 _ _ _ geom
    have z := pow_le_pow_left₀ hm (show m ≤ 1.9357-0.349303*2.5905-0.18*v by linarith) 2
    linarith only [w,hp,z,a,b1,mul_nonneg (show 0 ≤ v-0.26 by linarith) (sub_nonneg.mpr b1)]
  by_cases b2 : v ≤ 0.525
  · have g := Sharper.support2 _ _ _ geom
    have z := pow_le_pow_left₀ hm (show m ≤ 2.09570-0.396864*2.5905-0.26*v by linarith) 2
    linarith only [w,hp,z,b1,b2,mul_nonneg (show 0 ≤ v-0.453 by linarith) (sub_nonneg.mpr b2)]
  by_cases b3 : v ≤ 0.59
  · have g := Sharper.support3 _ _ _ geom
    have z := pow_le_pow_left₀ hm (show m ≤ 2.200302-0.427172*2.5905-0.31*v by linarith) 2
    linarith only [w,hp,z,b2,b3,mul_nonneg (show 0 ≤ v-0.525 by linarith) (sub_nonneg.mpr b3)]
  · have g := Sharper.support4 _ _ _ geom
    have z := pow_le_pow_left₀ hm (show m ≤ 2.391293-0.481126*2.5905-0.4*v by linarith) 2
    linarith only [w,hp,z,b3,d,mul_nonneg (show 0 ≤ v-0.59 by linarith) (sub_nonneg.mpr d)]

#print axioms finish
end Sharper
