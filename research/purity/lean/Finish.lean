import Blocks
noncomputable section
namespace SharedR
set_option maxHeartbeats 6200000
def Top4 (W L P : ℝ) : Prop :=
  ∃ m v : ℝ, 0 ≤ m ∧ 0 ≤ v ∧ v^2 ≤ P ∧ W ≤ m^2 + (v^2+P)/2 ∧
    12*m^2 ≤ (6-L)^2 ∧ Blocks m v L

theorem finish (W L P : ℝ) (hl : 2.5921 ≤ L) (hl' : L ≤ 4)
    (hp : P ≤ ((4-2.5921)^2/4)) (h : Top4 W L P) : W < 251/200 := by
  obtain ⟨m,v,hm,hv,hvp,w,zero,geom⟩ := h
  by_cases a : v ≤ 0.277
  · linarith only [w,zero,hp,pow_le_pow_left₀ hv a 2,
      pow_le_pow_left₀ (show 0 ≤ 6-L by linarith) (show 6-L ≤ 6-2.5921 by linarith) 2]
  by_cases b : v ≤ 0.508
  · have g := support1 _ _ _ geom
    have z := pow_le_pow_left₀ hm (show m ≤ 1.9846-0.364015*2.5921-0.205*v by linarith) 2
    linarith only [w,hp,z,a,b,mul_nonneg (show 0 ≤ v-0.277 by linarith) (sub_nonneg.mpr b)]
  have g := support2 _ _ _ geom
  have d : v ≤ 0.704 := by
    by_contra! big
    linarith only [hvp,hp,big,sq_nonneg (v-0.704)]
  have z := pow_le_pow_left₀ hm (show m ≤ 2.2645-0.445489*2.5921-0.34*v by linarith) 2
  linarith only [w,hp,z,b,d,mul_nonneg (show 0 ≤ v-0.508 by linarith) (sub_nonneg.mpr d)]

#print axioms finish
end SharedR
