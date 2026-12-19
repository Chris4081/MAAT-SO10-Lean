import MAATSO10.NinthGeometry

/-! Large overlap in the fixed examples. The witnesses g are slopes
for a lower bound on the radial square. All intervals are closed at the join. -/
noncomputable section
namespace MAAT.Benchmark.Nine
open Heavy
set_option maxHeartbeats 3200000

lemma cost (r d u : ℝ) (hr : 0.77 ≤ r) (hu : 0 ≤ u) (hd : u^2 ≤ 31.25*d^2) :
    ∃ g : ℝ, 0 < g*(1-r^2-d^2)-g^2/12*d^2+0.0835*(8*r^2+7/85*u^2)
      -0.148*(3*r+u)+0.0377*d^2*(3*r+u)^2 := by
  rcases le_or_gt u 0.92 with h|u1
  · refine ⟨0.195,?_⟩
    have low : 0.195+0.195^2/12 ≤ 0.0377*(3*r+u)^2 := by
      linarith only [hr,hu,sq_nonneg (3*r+u-(2.31+0))]
    linarith only [hr,h,sq_nonneg (r-(0.77)),sq_nonneg (u-0.92),
      mul_le_mul_of_nonneg_right low (sq_nonneg d)]
  rcases le_or_gt u 1.4 with h|u2
  · refine ⟨0.37,?_⟩
    have low : 0.37+0.37^2/12 ≤ 0.0377*(3*r+u)^2 := by
      linarith only [hr,u1,sq_nonneg (3*r+u-(2.31+0.92))]
    linarith only [hr,h,sq_nonneg (r-(0.77)),sq_nonneg (u-1.4),
      mul_le_mul_of_nonneg_right low (sq_nonneg d)]
  rcases le_or_gt u 1.6 with h|u3
  · refine ⟨0.43,?_⟩
    have low : 0.43+0.43^2/12 ≤ 0.0377*(3*r+u)^2 := by
      linarith only [hr,u2,sq_nonneg (3*r+u-(2.31+1.4))]
    linarith only [hr,h,sq_nonneg (r-(0.222/0.238)),sq_nonneg (u-1.6),
      mul_le_mul_of_nonneg_right low (sq_nonneg d)]
  rcases le_or_gt r 0.8 with last|r08
  · refine ⟨0.55,?_⟩
    have poly : 0 < 0.27 - 0.148*u + 0.0835*7/85*u^2 +
        (0.032*u^2)*(0.0377*(3*0.77+u)^2-(0.55+0.55^2/12)) := by
      linarith only [hu,sq_nonneg (u-2.46),mul_nonneg hu (sq_nonneg (u-2.46)),
        sq_nonneg (u^2-2.46^2),sq_nonneg (u-2.46+0.05),sq_nonneg (u-2.46-0.05)]
    have hh : 0 ≤ 0.0377*(3*0.77+u)^2-(0.55+0.55^2/12) := by
      linarith only [u3,sq_nonneg (u-1.6)]
    linarith only [last,sq_nonneg (r-0.8),poly,mul_le_mul_of_nonneg_right hd hh,
      mul_le_mul_of_nonneg_left (Eight.shift (by norm_num) hr hu) (sq_nonneg d)]
  rcases le_or_gt r 0.83 with last|r083
  · refine ⟨0.57,?_⟩
    have poly : 0 < 0.2688 - 0.148*u + 0.0835*7/85*u^2 +
        (0.032*u^2)*(0.0377*(3*0.8+u)^2-(0.57+0.57^2/12)) := by
      linarith only [hu,sq_nonneg (u-2.442),mul_nonneg hu (sq_nonneg (u-2.442)),
        sq_nonneg (u^2-2.442^2),sq_nonneg (u-2.442+0.05),sq_nonneg (u-2.442-0.05)]
    have hh : 0 ≤ 0.0377*(3*0.8+u)^2-(0.57+0.57^2/12) := by
      linarith only [u3,sq_nonneg (u-1.6)]
    linarith only [last,sq_nonneg (r-0.83),poly,mul_le_mul_of_nonneg_right hd hh,
      mul_le_mul_of_nonneg_left (Eight.shift (by norm_num) r08.le hu) (sq_nonneg d)]
  rcases le_or_gt r 0.85 with last|r085
  · refine ⟨0.6,?_⟩
    have poly : 0 < 0.2715 - 0.148*u + 0.0835*7/85*u^2 +
        (0.032*u^2)*(0.0377*(3*0.83+u)^2-(0.6+0.6^2/12)) := by
      linarith only [hu,sq_nonneg (u-2.433),mul_nonneg hu (sq_nonneg (u-2.433)),
        sq_nonneg (u^2-2.433^2),sq_nonneg (u-2.433+0.05),sq_nonneg (u-2.433-0.05)]
    have hh : 0 ≤ 0.0377*(3*0.83+u)^2-(0.6+0.6^2/12) := by
      linarith only [u3,sq_nonneg (u-1.6)]
    linarith only [last,sq_nonneg (r-0.85),poly,mul_le_mul_of_nonneg_right hd hh,
      mul_le_mul_of_nonneg_left (Eight.shift (by norm_num) r083.le hu) (sq_nonneg d)]
  rcases le_or_gt r 0.87 with last|r087
  · refine ⟨0.61,?_⟩
    have poly : 0 < 0.2675 - 0.148*u + 0.0835*7/85*u^2 +
        (0.032*u^2)*(0.0377*(3*0.85+u)^2-(0.61+0.61^2/12)) := by
      linarith only [hu,sq_nonneg (u-2.417),mul_nonneg hu (sq_nonneg (u-2.417)),
        sq_nonneg (u^2-2.417^2),sq_nonneg (u-2.417+0.05),sq_nonneg (u-2.417-0.05)]
    have hh : 0 ≤ 0.0377*(3*0.85+u)^2-(0.61+0.61^2/12) := by
      linarith only [u3,sq_nonneg (u-1.6)]
    linarith only [last,sq_nonneg (r-0.87),poly,mul_le_mul_of_nonneg_right hd hh,
      mul_le_mul_of_nonneg_left (Eight.shift (by norm_num) r085.le hu) (sq_nonneg d)]
  rcases le_or_gt r 0.885 with last|r0885
  · refine ⟨0.63,?_⟩
    have poly : 0 < 0.2668 - 0.148*u + 0.0835*7/85*u^2 +
        (0.032*u^2)*(0.0377*(3*0.87+u)^2-(0.63+0.63^2/12)) := by
      linarith only [hu,sq_nonneg (u-2.411),mul_nonneg hu (sq_nonneg (u-2.411)),
        sq_nonneg (u^2-2.411^2),sq_nonneg (u-2.411+0.05),sq_nonneg (u-2.411-0.05)]
    have hh : 0 ≤ 0.0377*(3*0.87+u)^2-(0.63+0.63^2/12) := by
      linarith only [u3,sq_nonneg (u-1.6)]
    linarith only [last,sq_nonneg (r-0.885),poly,mul_le_mul_of_nonneg_right hd hh,
      mul_le_mul_of_nonneg_left (Eight.shift (by norm_num) r087.le hu) (sq_nonneg d)]
  rcases le_or_gt r 0.9 with last|r09
  · refine ⟨0.57,?_⟩
    have poly : 0 < 0.2497 - 0.148*u + 0.0835*7/85*u^2 +
        (0.032*u^2)*(0.0377*(3*0.885+u)^2-(0.57+0.57^2/12)) := by
      linarith only [hu,sq_nonneg (u-2.33),mul_nonneg hu (sq_nonneg (u-2.33)),
        sq_nonneg (u^2-2.33^2),sq_nonneg (u-2.33+0.05),sq_nonneg (u-2.33-0.05)]
    have hh : 0 ≤ 0.0377*(3*0.885+u)^2-(0.57+0.57^2/12) := by
      linarith only [u3,sq_nonneg (u-1.6)]
    linarith only [last,sq_nonneg (r-0.9),poly,mul_le_mul_of_nonneg_right hd hh,
      mul_le_mul_of_nonneg_left (Eight.shift (by norm_num) r0885.le hu) (sq_nonneg d)]
  refine ⟨0.43,?_⟩
  have poly : 0 < 0.2229 - 0.148*u + 0.0835*7/85*u^2 +
      (0.032*u^2)*(0.0377*(3*0.9+u)^2-(0.43+0.43^2/12)) := by
    linarith only [hu,sq_nonneg (u-2.173),mul_nonneg hu (sq_nonneg (u-2.173)),
      sq_nonneg (u^2-2.173^2),sq_nonneg (u-2.173+0.05),sq_nonneg (u-2.173-0.05)]
  have hh : 0 ≤ 0.0377*(3*0.9+u)^2-(0.43+0.43^2/12) := by
    linarith only [u3,sq_nonneg (u-1.6)]
  linarith only [sq_nonneg (r-0.222/0.238),poly,mul_le_mul_of_nonneg_right hd hh,
    mul_le_mul_of_nonneg_left (Eight.shift (by norm_num) r09.le hu) (sq_nonneg d)]

lemma large {n p c r d K : ℝ} (hp : 0 < p) (hr : 0 ≤ r) (hd : 0 ≤ d)
    (hs : n = r^2+d^2) (hP : 8*r^2*d^2 ≤ p) (hC : c ≤ 3*r*d^2+5.59*d^3)
    (h5 : 7*(max 0 (c-3*r*d^2))^2 ≤ 85*d^2*(p-8*r^2*d^2))
    (hR : 0.5929 < r^2) (km : 0.0377 ≤ K) :
    0 < 3*(n-1)^2+0.0835*p-0.148*c+K*c^2 := by
  by_contra! E
  have r8 : 0.77 ≤ r := by
    by_contra! h
    linarith only [hR,mul_le_mul_of_nonneg_right h.le hr,h]
  have bd := mul_le_mul_of_nonneg_right km (sq_nonneg c)
  by_cases small : c ≤ 3*r*d^2
  · have hh : 3*r ≤ 0.49*8*r^2 := by
      linarith only [r8,sq_nonneg (r-0.77)]
    linarith only [small,mul_le_mul_of_nonneg_right hh (sq_nonneg d),hP,hp,bd,
       sq_nonneg (n-1),sq_nonneg c,E]
  have hpos : 0 < c-3*r*d^2 := by linarith only [lt_of_not_ge small]
  have dp : 0 < d := by
    rcases hd.eq_or_lt with h|h
    · subst d
      linarith only [hC,hpos]
    · exact h
  have dd := sq_pos_of_pos dp
  let u := (c-3*r*d^2)/d^2
  have hu : 0 ≤ u := (div_pos hpos dd).le
  have uc : u*d^2=c-3*r*d^2 := div_mul_cancel₀ _ dd.ne'
  have uu : u ≤ 5.59*d := by
    apply le_of_mul_le_mul_right _ dd
    linarith only [uc,hC]
  have du : u^2 ≤ 31.25*d^2 := by
    linarith only [mul_le_mul_of_nonneg_left uu hu,mul_le_mul_of_nonneg_right uu hd,dd]
  rw [max_eq_right hpos.le,← uc] at h5
  have pp : (8*r^2+7/85*u^2)*d^2 ≤ p := by
    apply le_of_mul_le_mul_right _ dd
    linarith only [h5]
  have eq : (3*r+u)*d^2=c := by linarith only [uc]
  have sq : ((3*r+u)*d^2)^2=c^2 := by rw [eq]
  rw [hs] at E
  obtain ⟨g,hg⟩ := cost r d u r8 hu du
  linarith only [E,pp,eq,sq,bd,mul_pos hg dd,
    sq_nonneg (r^2+d^2-1+g/6*d^2)]

end MAAT.Benchmark.Nine
