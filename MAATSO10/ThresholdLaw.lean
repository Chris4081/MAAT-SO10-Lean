import MAATSO10.Threshold
/-! Global minimizers at, below, and above the threshold. -/
noncomputable section
namespace MAAT.Benchmark
open Heavy
set_option maxHeartbeats 450000
variable {k : ℝ}

lemma star_pos : 0 < star := lt_trans (by norm_num) star_bounds.1

theorem upper_side (hk : star < k) : ExactPair 1 (E k) := by
  have hp := star_pos.trans hk
  apply high_of_positive (by norm_num : (0:ℝ)<6) hp
  intro X ho
  by_cases hx : X ∈ zone
  · obtain ⟨_,_,_,hm⟩ := star_max
    exact (sign_rule hx hp.le).2.2.mpr ((hm X hx).trans_lt hk)
  exact outside_pos ho hx hp

theorem lower_side (hk : 0 ≤ k) (ht : k < star) :
    ∃ z, E k z < E k (X₀ 1,0) := by
  obtain ⟨X,hx,he,_⟩ := star_max
  refine ⟨(X,best 6 3 k X),?_⟩
  rw [attainment_Y k hk,show E k (X₀ 1,0) = 0 from zero_reference _ _ _ _ _ _ _]
  exact (sign_rule hx hk).1.mpr (he.symm ▸ ht)

theorem star_nonneg (X : Four) : 0 ≤ W star X := by
  by_cases ho : Orbit 1 X
  · obtain ⟨hn,hc,hp⟩ := on_orbit ho
    simp [expansion,hn,hc,hp]
  by_cases hx : X ∈ zone
  · obtain ⟨_,_,_,hm⟩ := star_max
    exact le_of_not_gt (fun e => not_lt_of_ge (hm _ hx) ((sign_rule hx star_pos.le).1.mp e))
  exact (outside_pos ho hx star_pos).le

theorem star_transition :
    Minimum (E star) (X₀ 1,0) ∧
    ∃ X Y, ¬ Orbit 1 X ∧ E star (X,Y) = 0 ∧ Minimum (E star) (X,Y) := by
  have hn : ∀ z, 0 ≤ E star z := by
    rintro ⟨X,Y⟩
    exact (star_nonneg X).trans (lower (by norm_num : (0:ℝ)<6) star_pos.le X Y)
  refine ⟨fun z => (zero_reference _ _ _ _ _ _ _).le.trans (hn z),?_⟩
  obtain ⟨X,hx,he,_⟩ := star_max
  have hz : E star (X,best 6 3 star X) = 0 :=
    (attainment_Y _ star_pos.le _).trans ((sign_rule hx star_pos.le).2.1.mpr he.symm)
  exact ⟨X,_,(zone_props hx).2,hz,fun z => hz.le.trans (hn z)⟩

theorem exact_threshold (hk : 0 ≤ k) : ExactPair 1 (E k) ↔ star < k := by
  refine ⟨?_,upper_side⟩
  intro h
  rcases lt_trichotomy k star with hlt | rfl | hgt
  · obtain ⟨z,hz⟩ := lower_side hk hlt
    exact False.elim (not_lt_of_ge ((h _).mpr ⟨reference_mem _,rfl⟩ z) hz)
  · obtain ⟨X,Y,hx,_,hm⟩ := star_transition.2
    exact False.elim (hx ((h _).mp hm).1)
  · exact hgt

theorem reference_threshold (hk : 0 ≤ k) :
    Minimum (E k) (X₀ 1,0) ↔ star ≤ k := by
  constructor
  · intro hm
    by_contra! h
    obtain ⟨z,hz⟩ := lower_side hk h
    exact not_lt_of_ge (hm z) hz
  · intro he
    rcases he.eq_or_lt with h|h
    · subst k; exact star_transition.1
    exact ((upper_side h) _).mpr ⟨reference_mem _,rfl⟩

theorem reduced_threshold (hk : 0 ≤ k) :
    (∀ X, 0 ≤ W k X) ↔ star ≤ k := by
  rw [← reference_threshold hk]
  have hz : E k (X₀ 1,0) = 0 := zero_reference _ _ _ _ _ _ _
  constructor
  · rintro h ⟨X,Y⟩
    rw [hz]
    exact (h X).trans (lower (by norm_num : (0:ℝ)<6) hk X Y)
  · intro hm X
    rw [← attainment_Y k hk X,← hz]
    exact hm _

end MAAT.Benchmark
