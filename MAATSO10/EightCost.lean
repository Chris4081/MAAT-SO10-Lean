import MAATSO10.EightGeometry

/-! Global benchmark, large overlap. Split by the normal cubic
coefficient and the leading amplitude, then use rational squares. -/
noncomputable section
namespace MAAT.Benchmark.Eight
open Heavy
set_option maxHeartbeats 2400000

lemma shift {r R u : ℝ} (h : 0 ≤ R) (hr : R ≤ r) (hu : 0 ≤ u) :
    (3*R+u)^2 ≤ (3*r+u)^2 :=
  pow_le_pow_left₀ (by positivity) (by linarith only [hr]) 2

lemma mid_poly (u : ℝ) (hu : 0 ≤ u) :
    0 < 0.237 - 0.148*u + 0.0835*7/85*u^2 +
      (0.032*u^2)*(0.041*(2.43+u)^2-0.4992) := by
  linarith only [hu,sq_nonneg (u-2.234),mul_nonneg hu (sq_nonneg (u-2.234)),
    sq_nonneg (u^2-2.234^2),sq_nonneg (u-2.3),sq_nonneg (u-2.2)]

lemma high_poly (u : ℝ) (hu : 0 ≤ u) :
    0 < 0.221 - 0.148*u + 0.0835*7/85*u^2 +
      (0.032*u^2)*(0.041*(2.58+u)^2-0.4347) := by
  linarith only [hu,sq_nonneg (u-2.117),mul_nonneg hu (sq_nonneg (u-2.117)),
    sq_nonneg (u^2-2.117^2),sq_nonneg (u-2.2),sq_nonneg (u-2)]

lemma cost (r d u : ℝ) (hr : 0.81 ≤ r) (hu : 0 ≤ u) (hd : u^2 ≤ 31.25*d^2) :
    ∃ g : ℝ, 0 < g*(1-r^2-d^2)-g^2/12*d^2+0.0835*(8*r^2+7/85*u^2)
      -0.148*(3*r+u)+0.041*d^2*(3*r+u)^2 := by
  rcases le_or_gt u 1.1 with h|h
  · refine ⟨0.23,?_⟩
    have low : 0.23+0.23^2/12 ≤ 0.041*(3*r+u)^2 := by
      linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.43)
        (show 2.43 ≤ 3*r+u by linarith only [hr,hu]) 2]
    linarith only [hr,h,sq_nonneg (r-0.81),sq_nonneg (u-1.1),
      mul_le_mul_of_nonneg_right low (sq_nonneg d)]
  rcases le_or_gt r 0.86 with h1|h1
  · refine ⟨0.48,?_⟩
    have hh : 0 ≤ 0.041*(2.43+u)^2-0.4992 := by
      linarith only [h,sq_nonneg (u-1.1)]
    linarith only [h1,sq_nonneg (r-0.86),mid_poly u hu,mul_le_mul_of_nonneg_right hd hh,
      mul_le_mul_of_nonneg_left (shift (by norm_num) hr hu) (sq_nonneg d)]
  refine ⟨0.42,?_⟩
  have hh : 0 ≤ 0.041*(2.58+u)^2-0.4347 := by
    linarith only [h,sq_nonneg (u-1.1)]
  linarith only [sq_nonneg (r-0.222/0.248),high_poly u hu,mul_le_mul_of_nonneg_right hd hh,
    mul_le_mul_of_nonneg_left (shift (by norm_num) h1.le hu) (sq_nonneg d)]

lemma large {n p c r d K : ℝ} (hp : 0 < p) (hr : 0 ≤ r) (hd : 0 ≤ d)
    (hs : n = r^2+d^2) (hP : 8*r^2*d^2 ≤ p) (hC : c ≤ 3*r*d^2+5.59*d^3)
    (h5 : 7*(max 0 (c-3*r*d^2))^2 ≤ 85*d^2*(p-8*r^2*d^2))
    (hR : 0.6561 < r^2) (km : 0.041 ≤ K) :
    0 < 3*(n-1)^2+0.0835*p-0.148*c+K*c^2 := by
  by_contra! E
  have r8 : 0.81 ≤ r := by
    by_contra! h
    linarith only [hR,mul_le_mul_of_nonneg_right h.le hr,h]
  have bd := mul_le_mul_of_nonneg_right km (sq_nonneg c)
  by_cases small : c ≤ 3*r*d^2
  · have hh : 3*r ≤ 0.47*8*r^2 := by
      linarith only [r8,sq_nonneg (r-0.81)]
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

end MAAT.Benchmark.Eight
