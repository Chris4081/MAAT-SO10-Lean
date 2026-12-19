import MAATSO10.BenchmarkChecks

/-! The exact threshold is a maximum on a compact set away from the simple orbit.
All quantities refer to the real benchmark at v=1, M=6, g=3. -/
noncomputable section
namespace MAAT.Benchmark
open Heavy Filter Topology
set_option maxHeartbeats 400000

def bare := V 1 a b 3
def slope (X : Four) := 9*(C X)^2 + 8*N X * bare X
def need (X : Four) := -288*bare X / slope X
def zone := closure {X | bare X < 0}
def star : ℝ := sSup (need '' zone)

lemma budget (k : ℝ) (X : Four) (hk : 0 ≤ k) :
    8*(36+k*N X)*W k X = 288*bare X + k*slope X := by
  have hn := nn X
  have hd : 0 < 8*(36+k*N X) := by positivity
  rw [expansion,slope,bare,V,K,one_pow,mul_one]
  field_simp
  ring

lemma attainment_Y (k : ℝ) (hk : 0 ≤ k) (X : Four) :
    E k (X,best 6 3 k X) = W k X := by
  have he := Heavy.square (v:=1) (a:=a) (b:=b) (l:=3) (g:=3)
    (by norm_num : (0:ℝ)<6) hk X 0
  simpa [dot,E,W] using he

lemma zone_props {X : Four} (h : X ∈ zone) : bare X ≤ 0 ∧ ¬ Orbit 1 X := by
  have hc : Continuous bare := (smoothV 1 a b 3 1).continuous
  refine ⟨closure_minimal (s := {z | bare z < 0}) (t := {z | bare z ≤ 0})
    (fun z hz => show bare z ≤ 0 from (show bare z < 0 from hz).le) (isClosed_le hc continuous_const) h,?_⟩
  intro ho
  exact (mem_closure_iff_frequently.mp h)
    ((local_orbit light_parameters X ho).mono fun _ ht => not_lt.mpr ht)

theorem compact_zone : IsCompact zone := by
  obtain ⟨B,hB⟩ := bounded_x 1 b light_parameters.2.1 light_parameters.2.2.1
  let R := Real.sqrt (24*B)
  apply (isCompact_Icc (a := fun _ : Blade => -R) (b := fun _ : Blade => R)).of_isClosed_subset
    isClosed_closure
  intro X hx
  have hn := hB X ((zone_props hx).1.trans (by norm_num))
  have bound : ∀ i, |X i| ≤ R := by
    intro i
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    linarith only [hn,coord_bound X i]
  exact ⟨fun i => (abs_le.mp (bound i)).1,fun i => (abs_le.mp (bound i)).2⟩

lemma slope_pos {X : Four} (h : X ∈ zone) : 0 < slope X := by
  obtain ⟨hv,ho⟩ := zone_props h
  have hn := nn X
  have pos := mul_pos (show 0 < 8*(36+3.56*N X) by positivity)
    (positive_range (k:=3.56) le_rfl X ho)
  rw [budget _ _ (by norm_num)] at pos
  linarith

lemma sign_rule {X : Four} (h : X ∈ zone) {k : ℝ} (hk : 0 ≤ k) :
    (W k X < 0 ↔ k < need X) ∧ (W k X = 0 ↔ k = need X) ∧
    (0 < W k X ↔ need X < k) := by
  have hn := nn X
  have hd : 0 < 8*(36+k*N X) := by positivity
  have he : 8*(36+k*N X)*W k X = slope X * (k - need X) := by
    rw [budget k X hk,need,mul_sub,mul_div_cancel₀ _ (slope_pos h).ne']
    ring
  have key := slope_pos h
  exact ⟨by rw [← mul_lt_mul_iff_right₀ hd,mul_zero,he,← sub_neg (a:=k) (b:=need X),
      show slope X * (k - need X) < 0 ↔ k - need X < 0 from by
        rw [← mul_lt_mul_iff_right₀ key (b := k-need X) (c := 0),mul_zero]],
    by rw [← mul_eq_zero_iff_left hd.ne',he,mul_eq_zero_iff_left key.ne',sub_eq_zero],
    by rw [← mul_pos_iff_of_pos_left hd,he,mul_pos_iff_of_pos_left key,sub_pos]⟩

lemma outside_pos {X : Four} (ho : ¬ Orbit 1 X) (h : X ∉ zone)
    {k : ℝ} (hk : 0 < k) : 0 < W k X := by
  have hv : 0 ≤ bare X := le_of_not_gt (fun e => h (subset_closure e))
  have hn := nn X
  change 0 < bare X + K k (N X)*(C X)^2
  by_cases hc : C X = 0
  · have hh := tenth_positive X ho
    change 0 < bare X + _ at hh
    simpa [hc] using hh
  · exact add_pos_of_nonneg_of_pos hv (mul_pos (by unfold K; positivity) (sq_pos_of_ne_zero hc))

lemma probe_zone : probe ∈ zone := by
  have hv := probe_negative
  have hn := nn probe
  change bare probe + K 0.764532 (N probe)*(C probe)^2 < 0 at hv
  have he : 0 ≤ K 0.764532 (N probe)*(C probe)^2 := by unfold K; positivity
  exact subset_closure (show bare probe < 0 by linarith)

lemma maximum_on {S : Set Four} (hc : IsCompact S) (hs : S.Nonempty) {f : Four → ℝ}
    (h : ContinuousOn f S) :
    ∃ X ∈ S, f X = sSup (f '' S) ∧ ∀ Y ∈ S, f Y ≤ sSup (f '' S) := by
  obtain ⟨X,hx,hm⟩ := hc.exists_isMaxOn hs h
  have he : IsGreatest (f '' S) (f X) := by
    refine ⟨⟨X,hx,rfl⟩,?_⟩
    rintro _ ⟨Y,hy,rfl⟩
    exact hm hy
  rw [he.csSup_eq]
  exact ⟨X,hx,rfl,fun _ hy => hm hy⟩

theorem star_max : ∃ X ∈ zone, need X = star ∧ ∀ Y ∈ zone, need Y ≤ star := by
  have h0 : Continuous bare := (smoothV 1 a b 3 1).continuous
  have hn := (smoothN 1).continuous
  have hc := (smoothC 1).continuous
  have hs : Continuous slope := (continuous_const.mul (hc.pow 2)).add
    ((continuous_const.mul hn).mul h0)
  have f : ContinuousOn need zone := ((continuous_const (y := (-288 : ℝ))).mul h0).continuousOn.div hs.continuousOn
    (fun _ hx => (slope_pos hx).ne')
  exact maximum_on compact_zone ⟨probe,probe_zone⟩ f

theorem star_bounds : 0.764532 < star ∧ star < 3.56 := by
  obtain ⟨X,hx,he,hm⟩ := star_max
  refine ⟨lt_of_lt_of_le ((sign_rule probe_zone (by norm_num : (0:ℝ)≤0.764532)).1.mp
    probe_negative) (hm _ probe_zone),?_⟩
  rw [← he]
  exact (sign_rule hx (by norm_num)).2.2.mp (positive_range le_rfl X (zone_props hx).2)

end MAAT.Benchmark
