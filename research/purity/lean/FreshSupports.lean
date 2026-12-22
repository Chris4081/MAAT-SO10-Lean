import Support91
noncomputable section
namespace FreshCap
open PositiveCap
set_option maxHeartbeats 6500000
theorem support0 (m v L : ℝ) (data : Data m v L) :
    m+0.18*v ≤ 1.864670-0.3293282*L := by
  apply support m v L 1.864670 0.3293282 0.18 (1368393/2500000) (801164482409/932335000000) (1488631592589511981/4005822412045000000) (129788646150258000/1488631592589511981) data <;> try norm_num
  rintro q g ⟨cap, h | ⟨w,h1,h2⟩⟩
  · linarith only [cap,h]
  · linarith only [h1,h2,sq_nonneg (q-1.1457),sq_nonneg (w-(2230482778415258859/12655833147479860951))]
#print axioms support0

theorem finish (W L : ℝ) (low : 2.5578 ≤ L) (joint : Joint W L) : W < 1.2425 := by
  obtain ⟨m,v,y,hm,hv,block,hi,del,even,data⟩ := joint
  have cap := pow_le_pow_left₀ (show 0 ≤ 4-L by linarith) (show 4-L ≤ 4-2.5578 by linarith) 2
  by_cases a : v ≤ 0.307
  · linarith only [even,pow_le_pow_left₀ hv a 2]
  have b : v ≤ 0.73 := by
    by_contra! h
    linarith only [cap,h,del,sq_nonneg y,sq_nonneg (v-0.73)]
  by_cases s : v ≤ 0.36
  · have u := support0 m v L data
    have r := pow_le_pow_left₀ hm (show m ≤ 1.864670-0.3293282*2.5578-0.18*v by linarith) 2
    linarith only [r,cap,del,block,a,s,
      mul_nonneg (show 0 ≤ v-0.307 by linarith) (sub_nonneg.mpr s)]
  by_cases q : v ≤ 0.49
  · have u := support1 m v L data
    have r := pow_le_pow_left₀ hm (show m ≤ 1.922-0.34644*2.5578-0.22*v by linarith) 2
    linarith only [r,cap,del,block,s,q,
      mul_nonneg (show 0 ≤ v-0.36 by linarith) (sub_nonneg.mpr q)]
  · have u := support2 m v L data
    have r := pow_le_pow_left₀ hm (show m ≤ 2.26-0.44424*2.5578-0.4*v by linarith) 2
    linarith only [r,cap,del,block,q,b,
      mul_nonneg (show 0 ≤ v-0.49 by linarith) (sub_nonneg.mpr b)]
#print axioms finish
end FreshCap
