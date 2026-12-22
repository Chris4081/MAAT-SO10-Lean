import Support91
noncomputable section
namespace SharedCap
open PositiveCap
set_option maxHeartbeats 6500000
theorem finish (W L : ℝ) (low : 2.5601 ≤ L) (joint : Joint W L) : W < 1.243 := by
  obtain ⟨m,v,y,hm,hv,block,hi,del,even,data⟩ := joint
  have cap := pow_le_pow_left₀ (show 0 ≤ 4-L by linarith) (show 4-L ≤ 4-2.5601 by linarith) 2
  by_cases a : v ≤ 0.303
  · linarith only [even,pow_le_pow_left₀ hv a 2]
  have b : v ≤ 0.73 := by
    by_contra! h
    linarith only [cap,h,del,sq_nonneg y,sq_nonneg (v-0.73)]
  by_cases q : v ≤ 0.49
  · have u := support1 m v L data
    have r := pow_le_pow_left₀ hm (show m ≤ 1.922-0.34644*2.5601-0.22*v by linarith) 2
    linarith only [r,cap,del,block,a,q,
      mul_nonneg (show 0 ≤ v-0.303 by linarith) (sub_nonneg.mpr q)]
  · have u := support2 m v L data
    have r := pow_le_pow_left₀ hm (show m ≤ 2.26-0.44424*2.5601-0.4*v by linarith) 2
    linarith only [r,cap,del,block,q,b,
      mul_nonneg (show 0 ≤ v-0.49 by linarith) (sub_nonneg.mpr b)]
#print axioms finish
end SharedCap
