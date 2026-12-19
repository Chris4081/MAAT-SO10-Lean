import MAATSO10.CayleySphere
/-! Scalar part of the spinor argument. The spectral realization of these
moments and the separate quartic estimate are explicit hypotheses. -/
noncomputable section
namespace MAAT.Benchmark.Moment
set_option maxHeartbeats 850000

structure Data (c : ℝ) where
  l : ℝ
  x : Fin 15 → ℝ
  w : Fin 15 → ℝ
  largest : ∀ i, x i ≤ l
  lower : ∀ i, 0 ≤ w i
  upper : ∀ i, w i ≤ 1
  rank : ∑ i, w i = 7
  orthogonal : ∑ i, w i * x i = -l
  second : l^2 + ∑ i, (x i)^2 = 224
  third : l^3 + ∑ i, (x i)^3 = 16*c

variable {c : ℝ} (z : Data c)

def defect (m x w : ℝ) := x^2 + 2*m*(w*x) + m^2*w

lemma defect_nonneg {w : ℝ} (hw : 0 ≤ w) (hu : w ≤ 1) (m x : ℝ) :
    0 ≤ defect m x w := by
  unfold defect
  linarith only [mul_nonneg hw (sq_nonneg (x+m)),mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg x)]

lemma total :
    ∑ i, defect (z.l/7) (z.x i) (z.w i) = 224 - 8*z.l^2/7 := by
  simp only [defect,Finset.sum_add_distrib,← Finset.mul_sum,z.rank,z.orthogonal]
  linarith only [z.second]

lemma small_bound (h : z.l ≤ 12) : c ≤ 168 := by
  have hh : ∑ i, (z.x i)^3 ≤ ∑ i, z.l*(z.x i)^2 := by
    apply Finset.sum_le_sum
    intro i _
    linarith only [mul_le_mul_of_nonneg_right (z.largest i) (sq_nonneg (z.x i))]
  rw [← Finset.mul_sum] at hh
  linarith only [h,hh,z.third,congrArg (fun r : ℝ => z.l*r) z.second]

lemma remaining (h : 12 < z.l) (i : Fin 15) : z.x i ≤ 8 := by
  have he : defect (z.l/7) (z.x i) (z.w i) ≤ 224 - 8*z.l^2/7 := by
    rw [← total z]
    exact Finset.single_le_sum (f:=fun j => defect (z.l/7) (z.x j) (z.w j))
      (fun j _ => defect_nonneg (z.lower j) (z.upper j) _ _) (Finset.mem_univ _)
  by_contra! hi
  have hl : 0 < z.l := by linarith
  have hx : 0 < z.x i := by linarith
  unfold defect at he
  linarith only [he,pow_le_pow_left₀ (by norm_num) h.le 2,pow_le_pow_left₀ (by norm_num) hi.le 2,
    show 0 ≤ 2*(z.l/7)*(z.w i*z.x i) by have := z.lower i; positivity,
    mul_nonneg (sq_nonneg (z.l/7)) (z.lower i)]

lemma majorant {m x w : ℝ} (hm : 0 ≤ m) (hx : x ≤ 8) (hw : 0 ≤ w) (hu : w ≤ 1) :
    x^3 ≤ 8*defect m x w + 3*m^2*(w*x) + 2*m^3*w := by
  unfold defect
  linarith only [mul_nonneg (mul_nonneg hw (sq_nonneg (x+m))) (show 0 ≤ 8+2*m-x by linarith),
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg x)) (sub_nonneg.mpr hx)]

theorem sharp (z : Data c) : c ≤ 168 := by
  rcases le_or_gt z.l 12 with h|h
  · exact small_bound z h
  have hl : 0 < z.l := by linarith
  have ht : 0 ≤ 224 - 8*z.l^2/7 := by
    rw [← total z]
    exact Finset.sum_nonneg fun i _ => defect_nonneg (z.lower i) (z.upper i) _ _
  have hu : z.l ≤ 14 := by nlinarith
  have he := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    majorant (m:=z.l/7) (by positivity) (remaining z h i) (z.lower i) (z.upper i)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,total,z.rank,z.orthogonal] at he
  have hp : 0 ≤ (14-z.l)*(3*z.l^2+14*z.l+196) :=
    mul_nonneg (sub_nonneg.mpr hu) (by positivity)
  linarith only [hp,he,z.third]

theorem conditional_threshold
    (spectra : ∀ y : Four, N y = 14 → Nonempty (Data |C y|))
    (quartic : ∀ y : Four, N y = 14 → 7*|C y| - (C y)^2/48 ≤ P y) :
    star = Ray.critical := by
  apply Ray.sphere_sufficient
  intro y hy
  obtain ⟨z⟩ := spectra y hy
  exact ⟨sharp z,quartic y hy⟩

end MAAT.Benchmark.Moment
