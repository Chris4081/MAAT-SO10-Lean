import Mathlib
/-! Global angular comparison. Only the differential bound at interior levels
is needed. No finiteness of the set of contacts with levels zero and one. -/
namespace PCT.Winkel
open Real Set

/-- Select a subinterval whose *interior* stays between the endpoint levels. -/
theorem cut (f : ℝ → ℝ) (hf : Continuous f) {a b : ℝ} (hab : a ≤ b) (h : f a < f b) :
    ∃ l r, a ≤ l ∧ l < r ∧ r ≤ b ∧ f l ≤ f a ∧ f b ≤ f r ∧
      ∀ t ∈ Ioo l r, f a < f t ∧ f t < f b := by
  have hc : IsCompact (Icc a b ∩ {t | f t ≤ f a}) :=
    isCompact_Icc.inter_right (isClosed_le hf continuous_const)
  obtain ⟨l,hl,hlm⟩ := hc.exists_isMaxOn ⟨a,⟨le_rfl,hab⟩,le_refl (f a)⟩ continuousOn_id
  have hc' : IsCompact (Icc l b ∩ {t | f b ≤ f t}) :=
    isCompact_Icc.inter_right (isClosed_le continuous_const hf)
  obtain ⟨r,hr,hrm⟩ := hc'.exists_isMinOn ⟨b,⟨hl.1.2,le_rfl⟩,le_refl (f b)⟩ continuousOn_id
  have hl' : f l ≤ f a := hl.2
  have hr' : f b ≤ f r := hr.2
  have hlt : l < r := lt_of_le_of_ne hr.1.1 (fun e => by rw [e] at hl'; linarith)
  refine ⟨l,r,hl.1.1,hlt,hr.1.2,hl',hr',?_⟩
  intro t ht
  have hat := hl.1.1.trans ht.1.le
  have htb := ht.2.le.trans hr.1.2
  exact ⟨lt_of_not_ge (fun e => ht.1.not_ge (hlm (a := t) ⟨⟨hat,htb⟩,e⟩)),
    lt_of_not_ge (fun e => ht.2.not_ge (hrm (a := t) ⟨⟨ht.1.le,htb⟩,e⟩))⟩

/-- f is p/P along a unit-speed arc. The interval may contain plateaus or
arbitrarily many contacts with the singular levels of the arcsine proof. -/
theorem local_arc (f d : ℝ → ℝ) {a b k : ℝ} (hf : Continuous f)
    (hab : a ≤ b) (hk : 0 ≤ k) (h0 : 0 ≤ f a) (h1 : f b ≤ 1)
    (hd : ∀ t ∈ Ioo a b, f a < f t → f t < f b →
      HasDerivAt f (d t) t ∧ (d t)^2 ≤ k^2*(1-(f t)^2)) :
    arcsin (f b) - arcsin (f a) ≤ k*(b-a) := by
  by_cases h : f b ≤ f a
  · exact (sub_nonpos.mpr (arcsin_le_arcsin h)).trans (mul_nonneg hk (sub_nonneg.mpr hab))
  obtain ⟨l,r,hal,hlr,hrb,hl,hr,ht⟩ := cut f hf hab (lt_of_not_ge h)
  let g := fun t => 1 / √(1 - (f t)^2) * d t
  have bound (t) (htr : t ∈ Ioo l r) :
      HasDerivAt (arcsin ∘ f) (g t) t ∧ g t ≤ k := by
    have hu := h0.trans_lt (ht t htr).1
    have hv := (ht t htr).2.trans_le h1
    obtain ⟨hder,hs⟩ := hd t ⟨hal.trans_lt htr.1, htr.2.trans_le hrb⟩ (ht t htr).1 (ht t htr).2
    refine ⟨(hasDerivAt_arcsin (by linarith : f t ≠ -1) hv.ne).comp t hder, ?_⟩
    have hq : 0 < 1 - (f t)^2 := by nlinarith
    have hsq := sq_sqrt hq.le
    have hle : d t ≤ k * √(1-(f t)^2) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,hsq]; exact hs
    dsimp [g]
    rw [one_div, inv_mul_eq_div]
    exact (div_le_iff₀ (sqrt_pos.mpr hq)).mpr hle
  obtain ⟨t,htt,heq⟩ := exists_hasDerivAt_eq_slope (arcsin ∘ f) g hlr
    (continuous_arcsin.comp hf).continuousOn (fun t htr => (bound t htr).1)
  have he := (bound t htt).2
  rw [heq, div_le_iff₀ (sub_pos.mpr hlr)] at he
  exact (sub_le_sub (arcsin_le_arcsin hr) (arcsin_le_arcsin hl)).trans
    (he.trans (mul_le_mul_of_nonneg_left (sub_le_sub hrb hal) hk))

theorem angular (f d : ℝ → ℝ) {a b k : ℝ} (hf : Continuous f)
    (hab : a ≤ b) (hk : 0 ≤ k) (h0 : 0 ≤ f a) (h1 : f b ≤ 1)
    (hd : ∀ t ∈ Ioo a b, 0 < f t → f t < 1 →
      HasDerivAt f (d t) t ∧ (d t)^2 ≤ k^2*(1-(f t)^2)) :
    arcsin (f b) - arcsin (f a) ≤ k*(b-a) := by
  apply local_arc f d hf hab hk h0 h1
  intro t ht lo hi
  exact hd t ht (h0.trans_lt lo) (hi.trans_le h1)

theorem direct_cap {a b θ k : ℝ} (hk : 0 < k) (ht : 0 ≤ θ) (ht' : θ ≤ π/2)
    (h : a-b ≤ k*θ) :
    cos θ ≤ cos (max 0 (a-b) / k) := by
  apply cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith)
  exact (div_le_iff₀ hk).mpr (by rw [mul_comm]; exact max_le (by positivity) h)

theorem algebraic_angle {Δ θ k : ℝ} (hk : 1 ≤ k)
    (ht : θ ≤ π/2) (hd : 0 ≤ Δ) (hd' : Δ ≤ π/2) (h : Δ ≤ k*θ) :
    sin Δ ≤ k*sin θ := by
  have kp : 0 < k := by linarith
  have hle : Δ/k ≤ θ := (div_le_iff₀ kp).mpr (by linarith)
  have hm := sin_le_sin_of_le_of_le_pi_div_two
    (by have hh : 0 ≤ Δ/k := (div_nonneg hd kp.le)
        linarith : -(π/2) ≤ Δ/k) ht hle
  have h₁ : 0 ≤ 1/k := by positivity
  have h₂ : 0 ≤ 1-1/k := sub_nonneg.mpr ((div_le_iff₀ kp).mpr (by linarith))
  have hs := strictConcaveOn_sin_Icc.concaveOn.2
    (show Δ ∈ Icc 0 π from ⟨hd,by linarith⟩)
    (show (0:ℝ) ∈ Icc 0 π from ⟨le_rfl,pi_pos.le⟩) h₁ h₂ (by ring)
  simp only [smul_eq_mul, sin_zero, mul_zero, add_zero, one_div, inv_mul_eq_div] at hs
  rw [mul_comm k]
  exact (div_le_iff₀ kp).mp (hs.trans hm)

theorem angular_abs (f d : ℝ → ℝ) {a b k : ℝ} (hf : Continuous f)
    (hab : a ≤ b) (hk : 0 ≤ k) (ha : f a ∈ Icc (0:ℝ) 1) (hb : f b ∈ Icc (0:ℝ) 1)
    (hd : ∀ t ∈ Ioo a b, 0 < f t → f t < 1 →
      HasDerivAt f (d t) t ∧ (d t)^2 ≤ k^2*(1-(f t)^2)) :
    |arcsin (f b) - arcsin (f a)| ≤ k*(b-a) := by
  apply abs_sub_le_iff.mpr
  refine ⟨angular f d hf hab hk ha.1 hb.2 hd,?_⟩
  let g (t : ℝ) := f (-t)
  have he (t : ℝ) (ht : t ∈ Ioo (-b) (-a)) (h0 : 0 < g t) (h1 : g t < 1) :
      HasDerivAt g (-d (-t)) t ∧ (-d (-t))^2 ≤ k^2*(1-(g t)^2) := by
    obtain ⟨hder,hs⟩ := hd (-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩ h0 h1
    refine ⟨?_,by rw [neg_sq]; exact hs⟩
    simpa [g,Function.comp_def] using hder.comp t (hasDerivAt_id' t).neg
  have hh := angular g (fun t => -d (-t)) (hf.comp continuous_neg) (neg_le_neg hab) hk
    (by simpa [g] using hb.1) (by simpa [g] using ha.2) he
  rw [show -a - -b = b-a by ring] at hh
  simpa [g] using hh

theorem algebraic_gap (x y θ k : ℝ) (hk : 1 ≤ k)
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (hxy : y ≤ x) (ht : θ ≤ π/2)
    (h : arcsin x - arcsin y ≤ k*θ) :
    x*√(1-y^2) - y*√(1-x^2) ≤ k*sin θ := by
  have hn := arcsin_nonneg.mpr hy.1
  have h1 := arcsin_le_pi_div_two x
  have hh := algebraic_angle hk ht (sub_nonneg.mpr (arcsin_le_arcsin hxy))
      (show arcsin x - arcsin y ≤ π/2 by linarith) h
  rw [sin_sub,cos_arcsin,cos_arcsin,sin_arcsin (by linarith [hx.1]) hx.2,
    sin_arcsin (by linarith [hy.1]) hy.2] at hh
  rw [mul_comm y]
  exact hh
end PCT.Winkel
