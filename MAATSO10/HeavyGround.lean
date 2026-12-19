import MAATSO10.HeavyReduction
/-! An existence result for the full, unexpanded two-field potential.
Only k varies inside a pair. This is separate from the numerical benchmark. -/
noncomputable section
namespace MAAT.Heavy
variable {v a b l M g k K : ℝ}
set_option maxHeartbeats 1300000

def Minimum (F : Fields → ℝ) (z : Fields) : Prop := ∀ w, F z ≤ F w
def ExactPair (v : ℝ) (F : Fields → ℝ) : Prop :=
  ∀ z, Minimum F z ↔ Orbit v z.1 ∧ z.2 = 0

lemma high_of_positive (hM : 0 < M) (hk : 0 < k)
    (hpos : ∀ x, ¬ Orbit v x → 0 < reduced v a b l M g k x) :
    ExactPair v (energy v a b l M g k) := by
  have clear (x y : Four) (hx : ¬ (Orbit v x ∧ y = 0)) :
      0 < energy v a b l M g k (x,y) := by
    by_cases h : Orbit v x
    · have hy : 0 < N y := N_pos (fun e => hx ⟨h,e⟩)
      rw [energy_orbit h]
      positivity
    · exact lt_of_lt_of_le (hpos x h) (lower hM hk.le x y)
  have hz (x : Four) (hx : Orbit v x) : energy v a b l M g k (x,0) = 0 := by
    rw [energy_orbit hx]; simp [dot]
  rintro ⟨x,y⟩
  constructor
  · intro hm
    by_contra hn
    have e := hm (X₀ v,0)
    rw [zero_reference] at e
    exact (not_lt.mpr e) (clear x y hn)
  · change Orbit v x ∧ y = 0 → _
    rintro ⟨hx,rfl⟩ ⟨u,w⟩
    rw [hz x hx]
    by_cases hu : Orbit v u ∧ w = 0
    · rw [hu.2,hz u hu.1]
    · exact (clear u w hu).le

lemma off_orbit (h : ExactGround v (Vhat v a b l K)) {x : Four} (hx : ¬ Orbit v x) :
    0 < Vhat v a b l K x := by
  by_contra! hle
  apply hx
  apply (h x).mp
  intro y
  have hr := (h (X₀ v)).mpr (reference_mem v) y
  rw [orbit_zero _ _ _ _ _ (reference_mem v)] at hr
  exact hle.trans hr

theorem large_g (h : Conditions v a b l) (hM : 0 < M) (hk : 0 < k) :
    ∃ G : ℝ, 0 < G ∧ ∀ g ≥ G, ExactPair v (energy v a b l M g k) := by
  obtain ⟨K₀,hK₀,hs⟩ := stabilization h
  obtain ⟨B,hB⟩ := bounded_x v b h.2.1 h.2.2.1
  let K := K₀+1
  have hp := hs K (by unfold K; linarith)
  have hv := h.1
  have hl := h.2.2.1
  have hK : 0 < K := by unfold K; positivity
  let T := K/v^2 * (8*(M^2+k*max B 0)) / k
  have ht : 0 < T := by unfold T; positivity
  refine ⟨Real.sqrt T, Real.sqrt_pos.mpr ht, ?_⟩
  intro g hg
  apply high_of_positive hM hk
  intro x hx
  have hd := denom hM hk.le x
  by_cases hn : V v a b l x ≤ 0
  · have hb : N x ≤ max B 0 :=
      (hB x (hn.trans (by positivity))).trans (le_max_left _ _)
    have hsq : T ≤ g^2 := by
      rw [← Real.sq_sqrt ht.le]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hg 2
    have he : K/v^2 ≤ k*g^2/(8*(M^2+k*N x)) := by
      apply (le_div_iff₀ (by positivity : 0 < 8*(M^2+k*N x))).mpr
      calc
        _ ≤ K/v^2 * (8*(M^2+k*max B 0)) := by gcongr
        _ ≤ _ := by rw [mul_comm k (g^2)]; exact (div_le_iff₀ hk).mp hsq
    apply lt_of_lt_of_le (off_orbit hp hx)
    unfold reduced Vhat
    exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_right he (sq_nonneg _))
  · unfold reduced
    exact add_pos_of_pos_of_nonneg (lt_of_not_ge hn) (by positivity)

theorem small_k (h : Conditions v a b l) (hM : 0 < M) (g : ℝ) (hk : 0 < k) :
    ∃ r : ℝ, 0 < r ∧ r < k ∧ ∃ z, energy v a b l M g r z < 0 := by
  let x := XC v b
  let y := (g/M) • U x
  have hv : V v a b l x < 0 := by
    have e := cayley_counterexample h
    rw [reference_energy] at e
    exact e
  let s := (dot x y)^2
  have hs : 0 ≤ s := sq_nonneg _
  let r := min (k/2) (-V v a b l x/(s+1))
  have hr : 0 < r := lt_min (by positivity) (div_pos (neg_pos.mpr hv) (by positivity))
  have hr' : r*(s+1) ≤ -V v a b l x := (le_div_iff₀ (by positivity : 0 < s+1)).mp (min_le_right _ _)
  refine ⟨r,hr,lt_of_le_of_lt (min_le_left _ _) (by linarith), (x,y),?_⟩
  have eh : M • y = g • U x := by unfold y; rw [smul_smul,mul_div_cancel₀ _ hM.ne']
  simp only [energy,eh,sub_self,n0]
  change V v a b l x + 0/2 + r*s/2 < 0
  linarith only [hr,hr',hv]

/-- Fix an admissible light sector and M,k>0. For every sufficiently large g
there is a smaller positive r with the same symmetries and a lower competitor. -/
theorem separation (h : Conditions v a b l) (hM : 0 < M) (hk : 0 < k) :
    ∃ G : ℝ, 0 < G ∧ ∀ g ≥ G, ∃ r : ℝ, 0 < r ∧ r < k ∧
      (∀ f, Symmetry (energy v a b l M g r) f ↔ Symmetry (energy v a b l M g k) f) ∧
      (∃ z, energy v a b l M g r z < energy v a b l M g r (X₀ v,0)) ∧
      ExactPair v (energy v a b l M g k) := by
  obtain ⟨G,hG,hg⟩ := large_g h hM hk
  refine ⟨G,hG,fun g h' => ?_⟩
  obtain ⟨r,hr,hrk,z,hz⟩ := small_k h hM g hk
  exact ⟨r,hr,hrk,fun _ => same_symmetries h.2.1 h.2.2.1 hM (hG.trans_le h') hr hk,
    ⟨z,by rw [zero_reference]; exact hz⟩,hg g h'⟩

end MAAT.Heavy
