import MAATSO10.BenchmarkGlobal
/-! Exact tests of two proposed strengthenings. Both fail.
The rational Cayley probe was selected after exploring the radial family. -/
noncomputable section
namespace MAAT.Benchmark
open Heavy
set_option maxHeartbeats 1300000

theorem switching_point :
    K 4 (9/4) = 1/10 ∧ K 4 3 = 3/32 ∧ K 4 3 < 1/10 := by
  norm_num [K]

/-- The naive global comparison with the constant 1/10 goes in the wrong
direction already on a particular rational multiple of the Cayley form. -/
theorem no_uniform_comparison :
    ∃ X, 2 < N X ∧ W 4 X < Vhat 1 a b 3 (1/10) X ∧ 0 < W 4 X := by
  let X := (1/2:ℝ) • phi
  have hn : N X = 7/2 := by rw [N_scale,phi_data.1]; norm_num
  have hc : C X = 21 := by rw [C_scale,phi_data.2.1]; norm_num
  refine ⟨X, by rw [hn]; norm_num, ?_, ?_⟩
  · rw [expansion,Vhat,V,hn,hc,formula]
    norm_num
  · exact lt_trans (by norm_num : (0:ℝ)<2.94645) (outer_four X (by rw [hn]; norm_num))

def probe : Four := (-(129:ℝ)/500) • phi

lemma probe_negative : W 0.764532 probe < 0 := by
  rw [expansion,probe,N_scale,P_scale,C_scale,phi_data.1,phi_data.2.2.2,phi_data.2.1]
  norm_num [K,a,b]

theorem K_mono {n k t : ℝ} (hn : 0 ≤ n) (hk : 0 ≤ k) (ht : k ≤ t) :
    K k n ≤ K t n := by
  have ht0 := hk.trans ht
  unfold K
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  linarith only [ht]

theorem failure_range {k : ℝ} (hk : 0 ≤ k) (ht : k ≤ 0.764532) :
    E k (probe,best 6 3 k probe) < E k (X₀ 1,0) := by
  have he : W k probe ≤ W 0.764532 probe := by
    rw [expansion,expansion]
    exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_right (K_mono (nn probe) hk ht)
      (sq_nonneg _))
  have hs := Heavy.square (v:=1) (a:=a) (b:=b) (l:=3) (g:=3)
    (by norm_num : (0:ℝ)<6) hk probe 0
  simp [dot] at hs
  rw [E,zero_reference,hs]
  exact lt_of_le_of_lt he probe_negative

theorem energy_certificate {k : ℝ} (hk : 3.56 ≤ k) (X Y : Four) :
    0 ≤ E k (X,Y) ∧ (E k (X,Y) = 0 ↔ Orbit 1 X ∧ Y = 0) := by
  have hz : E k (X₀ 1,0) = 0 := zero_reference _ _ _ _ _ _ _
  have hm := (ground_range hk (X₀ 1,0)).mpr ⟨reference_mem _,rfl⟩
  have h0 (z : Fields) : 0 ≤ E k z := hz.symm.le.trans (hm z)
  refine ⟨h0 _,?_,?_⟩
  · intro h
    exact (ground_range hk (X,Y)).mp (fun z => h.le.trans (h0 z))
  · intro h
    exact le_antisymm (((ground_range hk (X,Y)).mpr h _).trans hz.le) (h0 _)

theorem light_parameters : Conditions 1 a b 3 := by
  have ha : 0 < a := by norm_num [a]
  have hs : Real.sqrt 14 < 4 := by
    nlinarith only [Real.sq_sqrt (show (0:ℝ) ≤ 14 by norm_num)]
  refine ⟨by norm_num,ha,by norm_num,?_,?_⟩
  · exact lt_trans (show Real.sqrt 14/4 < 1 by linarith) (by norm_num [a,b])
  · norm_num [a,b]

open scoped Topology
theorem local_min {k : ℝ} (hk : 0 ≤ k) {X : Four} (hx : Orbit 1 X) :
    ∀ᶠ z in 𝓝 ((X,0) : Fields), E k (X,0) ≤ E k z := by
  have h : ∀ᶠ z in 𝓝 ((X,0) : Fields), 0 ≤ V 1 a b 3 z.1 :=
    (continuous_fst.tendsto ((X,0) : Fields)).eventually (local_orbit light_parameters X hx)
  filter_upwards [h] with z hz
  have he : E k (X,0) = 0 := by
    rw [E,energy_orbit hx]
    simp [dot]
  rw [he,E,energy]
  exact add_nonneg (add_nonneg hz (div_nonneg (nn _) (by norm_num)))
    (div_nonneg (mul_nonneg hk (sq_nonneg _)) (by norm_num))

theorem local_but_not_global :
    (∀ᶠ z in 𝓝 ((X₀ 1,0) : Fields), E (1/2) (X₀ 1,0) ≤ E (1/2) z) ∧
    ¬ Minimum (E (1/2)) (X₀ 1,0) :=
  ⟨local_min (by norm_num) (reference_mem 1), low_fails⟩

end MAAT.Benchmark
