import MAATSO10.CayleyRoot
/-! Global polynomial certificate on the entire signed Cayley line. -/
noncomputable section
namespace MAAT.Benchmark.Ray
open Heavy
set_option maxHeartbeats 1300000
def G (k t : ℝ) := 288*v t + k*d t
def DG (k u : ℝ) := 288*dv u + k*dd u
def c6 (k : ℝ) := k*(254016+112*A)
def c5 (k : ℝ) := 112*k*B
def c4 (k : ℝ) := 288*A-9408*k
def c3 := 288*B
def remainder (k u t : ℝ) :=
  let m := c6 k*u - 2*c5 k
  let n := c4 k*u - c3
  c6 k*t^4 + (m+c6 k*u+c5 k)*t^3 + (3*u*m+4*u*c5 k+c4 k)*t^2 +
    (4*u^2*m+5*u^2*c5 k+2*n+c3)*t +
    2*u^3*m + 5/2*u^3*c5 k + u*n + c3*u/2

lemma certificate (k u t : ℝ) :
    G k t = G k u + (t^2-u^2)/2*DG k u + (t-u)^2*remainder k u t := by
  unfold G DG v d dv dd remainder c6 c5 c4 c3
  ring

lemma rem_pos {k u t : ℝ} (hk : 0 < k) (hl : k < 1) (hu : 1/4 < u)
    (ht : 0 ≤ t) : 0 < remainder k u t := by
  have up : 0 < u := by linarith
  have h3 : 0 < c3 := by norm_num [c3,B,b]
  have h4 : 100000 < c4 k := by unfold c4 A a; linarith
  have p4 : 0 < c4 k := by linarith
  have p5 : 0 < c5 k := by unfold c5 B b; positivity
  have p6 : 0 < c6 k := by unfold c6 A a; positivity
  have m : 0 < c6 k*u - 2*c5 k := by
    have e : 0 < (254016+112*A)*u-224*B := by unfold A B a b; linarith
    unfold c6 c5
    linarith only [mul_pos hk e]
  have n : 0 < c4 k*u - c3 := by
    linarith only [mul_lt_mul_of_pos_right h4 up,hu,show c3 < 8000 by norm_num [c3,B,b]]
  unfold remainder
  dsimp only
  positivity

lemma stationary {u : ℝ} (h : Root u) :
    G (q u) u = 0 ∧ DG (q u) u = 0 := by
  have hd := (enclosure h).1.ne'
  constructor
  · rw [G,q,div_mul_cancel₀ _ hd]; ring
  · have he := h.2
    unfold eqn at he
    unfold DG q
    field_simp
    linear_combination 288*he

lemma line_certificate {u : ℝ} (h : Root u) (t : ℝ) :
    0 ≤ G (q u) t ∧ (G (q u) t = 0 ↔ t = u) := by
  have hk : 0 < q u := lt_trans (by norm_num [lo]) (enclosure h).2.1
  have hl : q u < 1 := lt_trans (enclosure h).2.2 (by norm_num [hi])
  have hu := (radius h).1
  have useful : ∀ s : ℝ, 0 ≤ s → 0 ≤ G (q u) s ∧ (G (q u) s = 0 ↔ s = u) := by
    intro s hs
    have he := rem_pos hk hl hu hs
    rw [certificate (q u) u s,(stationary h).1,(stationary h).2,mul_zero,zero_add,zero_add]
    exact ⟨mul_nonneg (sq_nonneg _) he.le,by simp [he.ne',sub_eq_zero]⟩
  rcases le_or_gt 0 t with ht|ht
  · exact useful t ht
  have hp := (useful (-t) (by linarith)).1
  have hb : 0 < B := by norm_num [B,b]
  have hdiff : G (q u) t - G (q u) (-t) = B*(-t)^3*(576+224*q u*t^2) := by
    unfold G v d; ring
  have hs : 0 < G (q u) t := by
    have hg : 0 < -t := by linarith
    have : 0 < G (q u) t - G (q u) (-t) := by rw [hdiff]; positivity
    linarith
  exact ⟨hs.le,iff_of_false hs.ne' (by linarith)⟩

lemma critical_pos : 0 < critical := lt_trans (by norm_num [lo]) critical_bounds.1

theorem line_minimum (t : ℝ) :
    0 ≤ W critical (X t) ∧ (W critical (X t) = 0 ↔ t = root) := by
  have hn := nn (X t)
  have hk := critical_pos
  have hd : 0 < 8*(36+critical*N (X t)) := by positivity
  have he : 8*(36+critical*N (X t))*W critical (X t) = G critical t := by
    rw [budget _ _ hk.le,restrict_bare,restrict_slope,G]
  have h : 0 ≤ G critical t ∧ (G critical t = 0 ↔ t = root) := line_certificate root_spec t
  rw [← he,mul_eq_zero_iff_left hd.ne',mul_nonneg_iff_of_pos_left hd] at h
  exact h

lemma root_zone {u : ℝ} (h : Root u) : X u ∈ zone := by
  have hk : 0 < q u := lt_trans (by norm_num [lo]) (enclosure h).2.1
  have he := (stationary h).1
  unfold G at he
  have hv : bare (X u) < 0 := by
    rw [restrict_bare]
    linarith only [he,mul_pos hk (enclosure h).1]
  exact subset_closure hv

theorem line_max {t : ℝ} (hx : X t ∈ zone) :
    need (X t) ≤ critical ∧ (need (X t) = critical ↔ t = root) := by
  have hs := sign_rule hx critical_pos.le
  exact ⟨le_of_not_gt fun e => not_lt_of_ge (line_minimum t).1 (hs.1.mpr e),
    by rw [eq_comm,← hs.2.1,(line_minimum t).2]⟩

theorem critical_le_star : critical ≤ star := by
  obtain ⟨_,_,_,hm⟩ := star_max
  exact (restrict_need root ▸ hm _ (root_zone root_spec) : q root ≤ star)

theorem global_interval : lo < star ∧ star < 3.56 :=
  ⟨critical_bounds.1.trans_le critical_le_star,star_bounds.2⟩

theorem cayley_iff : star = critical ↔ ∀ x : Four, 0 ≤ W critical x := by
  rw [reduced_threshold critical_pos.le]
  exact ⟨fun h => h.le,fun h => le_antisymm h critical_le_star⟩

theorem refutation_iff : critical < star ↔ ∃ x : Four, W critical x < 0 := by
  rw [← not_le,← reduced_threshold critical_pos.le]
  push Not
  rfl

theorem line_threshold {k : ℝ} (hk : 0 ≤ k) :
    (∀ t, 0 ≤ W k (X t)) ↔ critical ≤ k := by
  constructor
  · intro hm
    have hh := (sign_rule (root_zone root_spec) hk).1
    rw [restrict_need] at hh
    exact le_of_not_gt fun e => not_lt_of_ge (hm root) (hh.mpr e)
  intro h t
  apply (line_minimum t).1.trans
  rw [expansion,expansion]
  exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_right
    (K_mono (nn (X t)) critical_pos.le h) (sq_nonneg _))

theorem root_unique {u : ℝ} (h : Root u) : u = root := by
  have hk : 0 < q u := lt_trans (by norm_num [lo]) (enclosure h).2.1
  have h1 : critical ≤ q u := by
    apply (line_threshold hk.le).mp
    intro t
    have hn := nn (X t)
    apply nonneg_of_mul_nonneg_right _ (show 0 < 8*(36+q u*N (X t)) by positivity)
    rw [budget _ _ hk.le,restrict_bare,restrict_slope]
    exact (line_certificate h t).1
  rw [← restrict_need] at h1
  exact (line_max (root_zone h)).2.mp (le_antisymm (line_max (root_zone h)).1 h1)

end MAAT.Benchmark.Ray
