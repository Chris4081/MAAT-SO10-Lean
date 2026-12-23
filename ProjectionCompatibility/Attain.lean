import ProjectionCompatibility.Witness
import ProjectionCompatibility.Phase
namespace FullPf
open Matrix Finset Real PCT.Profil Set Filter Topology
noncomputable section
variable {K M : Type*} [RCLike K] [Fintype M] {r k : ℕ}
    {X Y : Space K r M} {D : Matrix M M K} {m s : ℝ}

lemma base_alt (k : ℕ) : base k = (√((k:ℝ)+1))^(k+1) := by
  have hh : ((√((k:ℝ)+1))^(k+1))^2 = (base k)^2 := by
    rw [← pow_mul,mul_comm (k+1),pow_mul,Real.sq_sqrt (by positivity),base_sq]
  have hp : 0 ≤ (√((k:ℝ)+1))^(k+1) := by positivity
  nlinarith [base_pos k]

lemma arc_weight (U : Matrix (Rows r) M K) (i : Rows r) (a t : ℝ) :
    arc (weighted U (w i 0 a)) (weighted U (w i 1 0)) t =
      weighted U (w i (sin t) (cos t*a)) := by
  ext ⟨j,l⟩
  simp only [arc,PiLp.add_apply,PiLp.smul_apply,weight_entry,smul_smul]
  by_cases hj : j=i <;> simp [w,hj]

def wave (k : ℕ) (t : ℝ) := sin t * cos t^(k+1)

theorem family (hk : k+2 = 2*r) (hs : Selected D r m) :
    ∃ X Y : Space K r M, Pair X Y ∧ ∀ t, f k D m (arc X Y t) = |wave k t| := by
  obtain ⟨U,hu,hg⟩ := top_frame hs
  let i : Rows r := (⟨0,by omega⟩,false)
  refine ⟨_,_,weight_pair hk hu i,?_⟩
  intro t
  rw [arc_weight,f,amp,val,weighted,mat_pack,g_left,hg,det_diagonal]
  let b := cos t * (√((k:ℝ)+1))⁻¹
  have e : (∏ j, (w i (sin t) b j : K)) = ((sin t*b^(k+1) : ℝ):K) := by
    rw [← weight_prod hk i (sin t) b];simp
  rw [e,norm_mul,RCLike.norm_ofReal,RCLike.norm_ofReal,abs_of_pos hs.pos]
  have he : sin t*b^(k+1) = wave k t / base k := by
    rw [base_alt];unfold b wave; rw [mul_pow,inv_pow]; ring
  rw [he,abs_div,abs_of_pos (base_pos k)]
  have := base_pos k
  have := hs.pos
  field_simp [base_pos k]

def Valid (k : ℕ) (s : ℝ) : Prop := 0 ≤ s ∧ s^2 ≤ psi k (tip k)

theorem wave_at (h : Valid k s) :
    timeAt k s ∈ Icc 0 (π/2) ∧ sin (timeAt k s)^2 = branch k (s^2) ∧
    wave k (timeAt k s) = s := by
  obtain ⟨hb,he⟩ := branch_valid ⟨sq_nonneg _,h.2⟩
  have hc : coord k s ∈ Icc (0:ℝ) 1 :=
    ⟨sqrt_nonneg _,sqrt_le_one.mpr (hb.2.trans (tip_bounds k).2.le)⟩
  have ht : timeAt k s ∈ Icc 0 (π/2) :=
    ⟨arcsin_nonneg.mpr hc.1, arcsin_le_pi_div_two _⟩
  have hn : sin (timeAt k s) = coord k s := sin_arcsin (by linarith [hc.1]) hc.2
  have eq : sin (timeAt k s)^2 = branch k (s^2) := by rw [hn,coord,Real.sq_sqrt hb.1]
  refine ⟨ht,eq,?_⟩
  have hw : wave k (timeAt k s)^2 = s^2 := by
    rw [wave,mul_pow,← pow_mul,mul_comm (k+1),pow_mul,cos_sq',eq];exact he
  have hp : 0 ≤ wave k (timeAt k s) := by
    rw [wave,hn]
    exact mul_nonneg hc.1 (pow_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith [ht.1,pi_pos],ht.2⟩) _)
  nlinarith [h.1]

theorem realize (hh : Pair X Y) (hf : ∀ t, f k D m (arc X Y t) = |wave k t|)
    (h : Valid k s) :
    ‖arc X Y (timeAt k s)‖ = 1 ∧ f k D m (arc X Y (timeAt k s)) = s :=
  ⟨hh.unit _,by rw [hf,(wave_at h).2.2,abs_of_nonneg h.1]⟩

theorem realize_grad (hk : k+2 = 2*r) (hs : Selected D r m)
    (hh : Pair X Y) (hf : ∀ t, f k D m (arc X Y t) = |wave k t|)
    (h : Valid k s) (hp : 0 < s) :
    ‖sgrad (f k D m) (arc X Y (timeAt k s))‖^2 = rate k (branch k (s^2)) := by
  let t := timeAt k s
  obtain ⟨hx,he⟩ := realize hh hf h
  have hp' : 0 < f k D m (arc X Y (timeAt k s)) := by rwa [he]
  have hu := sphere_upper hk hs hx hp'
  rw [he] at hu
  refine le_antisymm hu ?_
  have hw : 0 < wave k t := (wave_at h).2.2.symm ▸ hp
  have hc : Continuous (wave k) := by unfold wave;fun_prop
  have ht : (f k D m ∘ arc X Y) =ᶠ[𝓝 t] wave k := by
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hw)] with a ha
    exact (hf a).trans (abs_of_pos ha)
  have hd := (curve k t).congr_of_eventuallyEq ht
  have hb := path_bound (arc_diff X Y t) (hh.tangent t).1 (hh.tangent t).2 hp' hd
  have hl := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs,curve_rate,show sin t^2 = _ from (wave_at h).2.1] at hl
  exact hl
end
end FullPf
