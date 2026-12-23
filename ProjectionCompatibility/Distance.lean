import ProjectionCompatibility.Profile
import ProjectionCompatibility.Arc

/-! Inverse of the increasing branch, including the two singular endpoints. -/
namespace PCT.Profil
open Real Set Topology
noncomputable section

def branch (k : ℕ) (y : ℝ) : ℝ :=
  if h : y ∈ Icc 0 (psi k (tip k)) then (root_unique k h).exists.choose else 0

lemma branch_valid {k : ℕ} {y : ℝ} (hy : y ∈ Icc 0 (psi k (tip k))) :
    branch k y ∈ Icc 0 (tip k) ∧ psi k (branch k y) = y := by
  rw [branch,dif_pos hy]
  exact (root_unique k hy).exists.choose_spec

lemma branch_mem (k : ℕ) (y : ℝ) : branch k y ∈ Icc 0 (tip k) := by
  by_cases h : y ∈ Icc 0 (psi k (tip k))
  · exact (branch_valid h).1
  · rw [branch,dif_neg h]; exact ⟨le_rfl,(tip_bounds k).1.le⟩

lemma branch_cont (k : ℕ) : ContinuousOn (branch k) (Icc 0 (psi k (tip k))) := by
  let g (x : Icc (0:ℝ) (tip k)) := psi k x
  have hc : Continuous g := by unfold g psi; fun_prop
  have hi : Function.Injective g := fun a b h =>
    Subtype.ext ((psi_mono k).injOn a.property b.property h)
  let f (y : ℝ) : Icc (0:ℝ) (tip k) := ⟨branch k y,branch_mem k y⟩
  have hf : ContinuousOn f (Icc 0 (psi k (tip k))) := by
    apply (hc.isClosedEmbedding hi).isEmbedding.continuousOn_iff.mpr
    exact continuousOn_id.congr (fun _ hy => (branch_valid hy).2)
  exact continuous_subtype_val.comp_continuousOn hf

lemma branch_deriv {k : ℕ} {y : ℝ} (hy : y ∈ Ioo 0 (psi k (tip k))) :
    HasDerivAt (branch k) (slope k (branch k y))⁻¹ y := by
  obtain ⟨hu,he⟩ := branch_valid (Ioo_subset_Icc_self hy)
  have ht : branch k y < tip k :=
    lt_of_le_of_ne hu.2 (fun h => by rw [h] at he; exact hy.2.ne he.symm)
  have hn := Icc_mem_nhds hy.1 hy.2
  exact HasDerivAt.of_local_left_inverse ((branch_cont k).continuousAt hn)
    (psi_deriv _ _) (slope_pos ht).ne' (Filter.eventually_of_mem hn (fun _ h => (branch_valid h).2))

lemma rate_identity (k : ℕ) (u : ℝ) :
    psi k u * rate k u = u*(1-u)*(slope k u)^2 := by
  unfold psi rate slope
  rw [pow_succ]; ring

def coord (k : ℕ) (s : ℝ) : ℝ := √(branch k (s^2))

lemma transformed {k : ℕ} {f : ℝ → ℝ} {d t : ℝ}
    (h0 : 0 < f t) (h1 : (f t)^2 < psi k (tip k)) (hf : HasDerivAt f d t)
    (hd : Data k (f t) d) :
    ∃ v, HasDerivAt (coord k ∘ f) v t ∧ v^2 ≤ 1 - (coord k (f t))^2 := by
  let u := branch k ((f t)^2)
  have hy : (f t)^2 ∈ Ioo 0 (psi k (tip k)) := ⟨by positivity,h1⟩
  obtain ⟨hu,he⟩ := branch_valid (Ioo_subset_Icc_self hy)
  change psi k u = (f t)^2 at he
  have hi : 0 < u := lt_of_le_of_ne hu.1 (fun h => by
    rw [← h] at he; simp [psi] at he; exact hy.1.ne he)
  have ht : u < tip k := lt_of_le_of_ne hu.2 (fun h => by
    rw [h] at he; exact h1.ne he.symm)
  have hr : psi k u = (f t)^2 := he
  have hq := (branch_deriv hy).comp t (hf.fun_pow 2)
  have hp := slope_pos ht
  have hb : (f t)^2*d^2 ≤ u*(1-u)*(slope k u)^2 := by
    rw [← rate_identity,hr]
    exact mul_le_mul_of_nonneg_left (profile h0 hd hu he) (sq_nonneg _)
  refine ⟨_,hq.sqrt hi.ne',?_⟩
  change ((slope k u)⁻¹ * (↑(2:ℕ)*(f t)^(2-1:ℕ)*d)/(2*√u))^2 ≤ 1-(√u)^2
  rw [sq_sqrt hi.le, div_pow,div_le_iff₀ (by positivity),mul_pow (2:ℝ),sq_sqrt hi.le]
  norm_num
  field_simp
  nlinarith only [hb]

theorem distance {k : ℕ} (f : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) (hf : Continuous f)
    (hr : ∀ t, 0 ≤ f t ∧ (f t)^2 ≤ psi k (tip k))
    (hd : ∀ t ∈ Ioo a b, 0 < f t → (f t)^2 < psi k (tip k) →
      ∃ d, HasDerivAt f d t ∧ Data k (f t) d) :
    |arcsin (coord k (f b)) - arcsin (coord k (f a))| ≤ b-a := by
  have hc : Continuous (coord k ∘ f) :=
    ((branch_cont k).comp_continuous (hf.pow 2)
      (fun t => ⟨sq_nonneg _,(hr t).2⟩)).sqrt
  have hr' (t : ℝ) : coord k (f t) ∈ Icc (0:ℝ) 1 :=
    ⟨sqrt_nonneg _,sqrt_le_one.mpr ((branch_mem k _).2.trans (tip_bounds k).2.le)⟩
  let g := coord k ∘ f
  have aux (t : ℝ) (ht : t ∈ Ioo a b) (h0 : 0 < g t)
      (hlt : g t < √(tip k)) :
      HasDerivAt g (deriv g t) t ∧ (deriv g t)^2 ≤ 1-(g t)^2 := by
    have htip : (f t)^2 < psi k (tip k) := by
      have hh := branch_valid (k:=k) (y:=(f t)^2) ⟨sq_nonneg _,(hr t).2⟩
      rw [← hh.2]
      apply psi_mono k hh.1 ⟨(tip_bounds k).1.le,le_rfl⟩
      exact lt_of_not_ge (fun h => hlt.not_ge (sqrt_le_sqrt h))
    have hu := (sqrt_pos.mp h0)
    have hpos : 0 < f t := lt_of_le_of_ne (hr t).1 (fun h => by
      have hh := (branch_valid (k:=k) (y:=(f t)^2) ⟨sq_nonneg _,(hr t).2⟩).2
      have hh' : 0 < psi k (branch k ((f t)^2)) :=
        mul_pos hu (pow_pos (sub_pos.mpr ((branch_mem k _).2.trans_lt (tip_bounds k).2)) _)
      rw [hh,← h] at hh'; norm_num at hh')
    obtain ⟨d,hder,hdata⟩ := hd t ht hpos htip
    obtain ⟨v,hv,hv'⟩ := transformed hpos htip hder hdata
    change HasDerivAt g v t at hv
    rw [hv.deriv]
    exact ⟨hv,hv'⟩
  have htop (t : ℝ) : g t ≤ √(tip k) := sqrt_le_sqrt (branch_mem k _).2
  have ha : 0 ≤ g a := (hr' a).1
  have hb : 0 ≤ g b := (hr' b).1
  apply abs_sub_le_iff.mpr
  constructor
  · rw [← one_mul (b-a)]
    apply PCT.Winkel.local_arc g (deriv g) hc hab zero_le_one ha (hr' b).2
    intro t ht lo hi
    simpa using aux t ht (ha.trans_lt lo) (hi.trans_le (htop b))
  · have hh : arcsin (g (- -a)) - arcsin (g (- -b)) ≤ 1*(-a - -b) := by
      apply PCT.Winkel.local_arc (fun t => g (-t)) (fun t => -deriv g (-t))
        (hc.comp continuous_neg) (neg_le_neg hab) zero_le_one
        (by simpa using hb) (by simpa using (show g a ≤ 1 from (hr' a).2))
      intro t ht lo hi
      simp only [neg_neg] at lo hi
      obtain ⟨hg,hh⟩ := aux (-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩
        (hb.trans_lt lo) (hi.trans_le (htop a))
      refine ⟨?_,by simpa using hh⟩
      simpa [Function.comp_def] using hg.comp t (hasDerivAt_id' t).neg
    rw [neg_neg,neg_neg,show 1*(-a - -b) = b-a by ring] at hh
    exact hh
end
end PCT.Profil
