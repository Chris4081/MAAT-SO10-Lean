import MAATSO10.TenProducts

/-! Large overlap in the fixed examples. The witnesses g are slopes
for a lower bound on the radial square. All intervals are closed at the join. -/
noncomputable section
namespace MAAT.Benchmark.Ten
open Heavy
set_option maxHeartbeats 3200000

lemma cost (r d u : ℝ) (hr : 0.70 ≤ r) (hu : 0 ≤ u) (hd : u^2 ≤ 15*d^2) :
    ∃ g : ℝ, 0 < g*(1-r^2-d^2)-g^2/12*d^2+0.0835*(8*r^2+7/85*u^2)
      -0.148*(3*r+u)+0.035*d^2*(3*r+u)^2 := by
  rcases le_or_gt u 0.6 with h|u1
  · refine ⟨0.152,?_⟩
    have low : 0.152+0.152^2/12 ≤ 0.035*(3*r+u)^2 := by
      linarith only [hr,hu,sq_nonneg (3*r+u-(2.1+0))]
    linarith only [hr,h,sq_nonneg (r-(0.70)),sq_nonneg (u-0.6),
      mul_le_mul_of_nonneg_right low (sq_nonneg d)]
  rcases le_or_gt u 1 with h|u2
  · refine ⟨0.249,?_⟩
    have low : 0.249+0.249^2/12 ≤ 0.035*(3*r+u)^2 := by
      linarith only [hr,u1,sq_nonneg (3*r+u-(2.1+0.6))]
    linarith only [hr,h,sq_nonneg (r-(0.70)),sq_nonneg (u-1),
      mul_le_mul_of_nonneg_right low (sq_nonneg d)]
  rcases le_or_gt u 1.3 with h|u3
  · refine ⟨0.327,?_⟩
    have low : 0.327+0.327^2/12 ≤ 0.035*(3*r+u)^2 := by
      linarith only [hr,u2,sq_nonneg (3*r+u-(2.1+1))]
    linarith only [hr,h,sq_nonneg (r-(0.70)),sq_nonneg (u-1.3),
      mul_le_mul_of_nonneg_right low (sq_nonneg d)]
  rcases le_or_gt u 1.5 with h|u4
  · refine ⟨0.391,?_⟩
    have low : 0.391+0.391^2/12 ≤ 0.035*(3*r+u)^2 := by
      linarith only [hr,u3,sq_nonneg (3*r+u-(2.1+1.3))]
    linarith only [hr,h,sq_nonneg (r-(0.222/0.277)),sq_nonneg (u-1.5),
      mul_le_mul_of_nonneg_right low (sq_nonneg d)]
  rcases le_or_gt u 1.6 with h|u5
  · refine ⟨0.437,?_⟩
    have low : 0.437+0.437^2/12 ≤ 0.035*(3*r+u)^2 := by
      linarith only [hr,u4,sq_nonneg (3*r+u-(2.1+1.5))]
    linarith only [hr,h,sq_nonneg (r-(0.222/0.231)),sq_nonneg (u-1.6),
      mul_le_mul_of_nonneg_right low (sq_nonneg d)]
  rcases le_or_gt r 0.75 with last|r1
  · refine ⟨0.46,?_⟩
    have poly : 0 < 0.2439 - 0.148*u + 0.0835*7/85*u^2 +
        (u^2/15)*(0.035*(3*0.7+u)^2-(0.46+0.46^2/12)) := by
      linarith only [hu,sq_nonneg (u-2.07),mul_nonneg hu (sq_nonneg (u-2.07)),
        sq_nonneg (u^2-2.07^2),sq_nonneg (u-2.07+0.05),sq_nonneg (u-2.07-0.05)]
    have hh : 0 ≤ 0.035*(3*0.7+u)^2-(0.46+0.46^2/12) := by
      linarith only [u5,sq_nonneg (u-1.6)]
    linarith only [last,sq_nonneg (r-0.75),poly,mul_le_mul_of_nonneg_right hd hh,
      mul_le_mul_of_nonneg_left (Eight.shift (by norm_num) hr hu) (sq_nonneg d)]
  rcases le_or_gt r 0.82 with last|r2
  · refine ⟨0.49,?_⟩
    have poly : 0 < 0.2455 - 0.148*u + 0.0835*7/85*u^2 +
        (u^2/15)*(0.035*(3*0.75+u)^2-(0.49+0.49^2/12)) := by
      linarith only [hu,sq_nonneg (u-2.041),mul_nonneg hu (sq_nonneg (u-2.041)),
        sq_nonneg (u^2-2.041^2),sq_nonneg (u-2.041+0.05),sq_nonneg (u-2.041-0.05)]
    have hh : 0 ≤ 0.035*(3*0.75+u)^2-(0.49+0.49^2/12) := by
      linarith only [u5,sq_nonneg (u-1.6)]
    linarith only [last,sq_nonneg (r-0.82),poly,mul_le_mul_of_nonneg_right hd hh,
      mul_le_mul_of_nonneg_left (Eight.shift (by norm_num) r1.le hu) (sq_nonneg d)]
  refine ⟨0.41,?_⟩
  have poly : 0 < 0.2189 - 0.148*u + 0.0835*7/85*u^2 +
      (u^2/15)*(0.035*(3*0.82+u)^2-(0.41+0.41^2/12)) := by
    linarith only [hu,sq_nonneg (u-1.84),mul_nonneg hu (sq_nonneg (u-1.84)),
      sq_nonneg (u^2-1.84^2),sq_nonneg (u-1.84+0.05),sq_nonneg (u-1.84-0.05)]
  have hh : 0 ≤ 0.035*(3*0.82+u)^2-(0.41+0.41^2/12) := by
    linarith only [u5,sq_nonneg (u-1.6)]
  linarith only [sq_nonneg (r-0.222/0.258),poly,mul_le_mul_of_nonneg_right hd hh,
    mul_le_mul_of_nonneg_left (Eight.shift (by norm_num) r2.le hu) (sq_nonneg d)]

lemma large {n p c r d K : ℝ} (hp : 0 < p) (hr : 0 ≤ r) (hd : 0 ≤ d)
    (hs : n = r^2+d^2) (hP : 8*r^2*d^2 ≤ p) (hC : c ≤ 3*r*d^2+3.85*d^3)
    (h5 : 7*(max 0 (c-3*r*d^2))^2 ≤ 85*d^2*(p-8*r^2*d^2))
    (hR : 0.49 < r^2) (km : 0.035 ≤ K) :
    0 < 3*(n-1)^2+0.0835*p-0.148*c+K*c^2 := by
  by_contra! E
  have r8 : 0.70 ≤ r := by
    by_contra! h
    linarith only [hR,mul_le_mul_of_nonneg_right h.le hr,h]
  have bd := mul_le_mul_of_nonneg_right km (sq_nonneg c)
  by_cases small : c ≤ 3*r*d^2
  · have hh : 3*r ≤ 0.54*8*r^2 := by
      linarith only [r8,sq_nonneg (r-0.70)]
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
  have uu : u ≤ 3.85*d := by
    apply le_of_mul_le_mul_right _ dd
    linarith only [uc,hC]
  have du : u^2 ≤ 15*d^2 := by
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

end MAAT.Benchmark.Ten
