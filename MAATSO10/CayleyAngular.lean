import MAATSO10.ThresholdUpper
/-! Reduction to an angular bound, independent of the model coefficients.
The universal angular statement is an explicit hypothesis. -/
noncomputable section
namespace MAAT.Benchmark.Ray
open Heavy
set_option maxHeartbeats 1000000

def Angular (x : Four) : Prop :=
  ∃ t s : ℝ, 0 ≤ t ∧ 0 ≤ s ∧ s ≤ 1 ∧ N x = 14*t^2 ∧ |C x| = 168*t^3*s ∧
    588*t^4*s*(2-s) ≤ P x

def base (t : ℝ) := 3*(14*t^2-1)^2
def linear (t : ℝ) := 1176*a*t^4-168*b*t^3
def quad (t : ℝ) := K critical (14*t^2)*168^2*t^6-588*a*t^4
def curve (t s : ℝ) := base t + linear t*s + quad t*s^2

lemma endpoint (t : ℝ) : curve t 1 = W critical (X t) := by
  obtain ⟨hn,hp,hc⟩ := data t
  rw [expansion,hn,hp,hc,curve,base,linear,quad]
  ring

lemma alternative {t : ℝ} (ht : 0 ≤ t) : quad t ≤ 0 ∨ 0 < linear t := by
  rcases le_or_gt t 0.26 with h|h
  · left
    have hk := critical_pos
    have hu : critical < 0.765 := critical_bounds.2.trans (by norm_num [hi])
    have hb : K critical (14*t^2) ≤ 0.765/32 := by
      apply (div_le_iff₀ (by positivity : 0 < 8*((6:ℝ)^2+critical*(14*t^2)))).mpr
      linarith only [hu,mul_nonneg hk.le (sq_nonneg t)]
    have hl : K critical (14*t^2)*168^2*t^2 ≤ 588*a := by
      unfold a
      linarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg t),pow_le_pow_left₀ ht h 2]
    unfold quad
    linarith only [mul_le_mul_of_nonneg_right hl (pow_nonneg ht 4)]
  · right
    have he : 0 < 1176*a*t-168*b := by unfold a b; linarith only [h]
    unfold linear
    linarith only [mul_pos he (pow_pos (show 0 < t by linarith) 3)]

lemma curve_nonneg {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (hu : s ≤ 1) :
    0 ≤ curve t s := by
  have hb : 0 ≤ base t := by unfold base; positivity
  by_cases h : quad t ≤ 0
  · have he : 0 ≤ curve t 1 := by rw [endpoint]; exact (line_minimum t).1
    have heq : curve t s = (1-s)*base t + s*curve t 1 + (-quad t)*s*(1-s) := by
      unfold curve; ring
    rw [heq]
    have hq := neg_nonneg.mpr h
    have hd := sub_nonneg.mpr hu
    positivity
  have hl := (alternative ht).resolve_left h
  have hq := lt_of_not_ge h
  unfold curve
  positivity

theorem angular_nonneg {x : Four} (h : Angular x) : 0 ≤ W critical x := by
  obtain ⟨t,s,ht,hs,hu,hn,hc,hp⟩ := h
  apply (curve_nonneg ht hs hu).trans
  have hb : 0 ≤ b := by norm_num [b]
  have ha : 0 ≤ a := by norm_num [a]
  have hl := mul_le_mul_of_nonneg_left (neg_abs_le (C x)) hb
  rw [hc] at hl
  have hh : C x ^ 2 = (168*t^3*s)^2 := by rw [← hc,sq_abs]
  rw [expansion,hn,hh,curve,base,linear,quad]
  linarith only [hl,mul_le_mul_of_nonneg_left hp ha]

theorem sufficient (h : ∀ x : Four, Angular x) : star = critical :=
  cayley_iff.mpr fun x => angular_nonneg (h x)

theorem necessary_for_refutation {x : Four} (h : W critical x < 0) : ¬ Angular x :=
  fun hx => not_lt_of_ge (angular_nonneg hx) h

theorem search_region {x : Four} (h : W critical x < 0) :
    0.71 < N x ∧ N x < 1.29 ∧ C x < 0 ∧ ¬ Angular x := by
  have hk := critical_pos
  have ht : 8/critical < (10.47:ℝ) := (div_lt_iff₀ hk).mpr (by
    have hl := critical_bounds.1
    unfold lo at hl
    linarith)
  have he := (exterior hk x).trans_lt h
  refine ⟨?_,?_,?_,necessary_for_refutation h⟩
  · by_contra! h1
    linarith only [ht,he,h1,sq_nonneg (N x-0.71)]
  · by_contra! h1
    linarith only [ht,he,h1,sq_nonneg (N x-1.29)]
  by_contra! hc
  have hp := (quartic_bounds x).2.trans (quartic_bounds x).1
  have hn := nn x
  have ha : 0 < a := by norm_num [a]
  have hb : 0 < b := by norm_num [b]
  rw [expansion] at h
  exact not_lt_of_ge (by unfold K; positivity) h

end MAAT.Benchmark.Ray
