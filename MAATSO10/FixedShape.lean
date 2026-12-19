import MAATSO10.SixLimit

/-! A weaker, polynomial target for the remaining constant 3/100.
Only the implication is proved here. -/
noncomputable section
namespace MAAT.Benchmark
open Heavy
set_option maxHeartbeats 1800000

def Shape03 (X : Four) : Prop :=
  31329*(N X)^3*(C X)^2 ≤ (100*N X*P X+30*(C X)^2)^2

lemma shape_linear {X : Four} (h : Shape03 X) {t : ℝ} (ht : t^2 = N X) :
    1.77*N X*t*|C X| ≤ N X*P X+0.30*(C X)^2 := by
  have hp := (quartic_bounds X).2.trans (quartic_bounds X).1
  have hn := nn X
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,ht,sq_abs]
  unfold Shape03 at h
  linarith only [h]

lemma small_radial {n c : ℝ} (hl : 0.753 < n) (hu : n ≤ 0.852)
    (hc : 0 < c) (hb : c^2 ≤ 156/5*n^3) :
    0 < n*(3*(n-1)^2-0.08*(1-n)*c)+(0.03*n-0.30*a)*c^2 := by
  have hn : 0 < n := by linarith
  have le : c^2 ≤ (5.2*n)^2 := by
    linarith only [hb,mul_le_mul_of_nonneg_right hu (sq_nonneg n),sq_pos_of_pos hn]
  have h1 := (sq_le_sq₀ hc.le (by positivity : 0 ≤ 5.2*n)).mp le
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ n*(1-n) from
    mul_nonneg hn.le (by linarith only [hu]))
  rcases le_total (0.03*n-0.30*a) 0 with h|h
  · have h3 := mul_le_mul_of_nonpos_left le h
    have h4 : 0 < 3*(n-1)^2-0.08*(1-n)*(5.2*n)+(0.03*n-0.30*a)*5.2^2*n := by
      unfold a
      linarith only [sq_nonneg (n-0.83),sq_nonneg (n-0.85)]
    linarith only [h3,h2,mul_pos hn h4]
  have h4 : 0 < 3*(n-1)^2-0.08*(1-n)*(5.2*n) := by
    linarith only [hu,sq_nonneg (n-0.852)]
  linarith only [mul_nonneg h (sq_nonneg c),h2,mul_pos hn h4]

lemma radial {n c t : ℝ} (hl : 0.753 < n) (hc : 0 < c) (ht : 0 ≤ t)
    (he : t^2 = n) (hb : c^2 ≤ 156/5*n^3) :
    0 < n*(3*(n-1)^2+(1.77*a*t-b)*c)+(0.03*n-0.30*a)*c^2 := by
  have hn : 0 < n := by linarith only [hl]
  have h0 : 0.86 ≤ t := by
    by_contra! h
    linarith only [mul_le_mul_of_nonneg_right h.le ht,h,he,hl]
  rcases le_or_gt 1 t with h|h
  · have hm : 1 ≤ n := by nlinarith only [h,he]
    have hl' : 0 ≤ 1.77*a*t-b := by unfold a b; linarith only [h]
    have hk : 0 < 0.03*n-0.30*a := by unfold a; linarith only [hm]
    positivity
  have hh : -0.08*(1-n) ≤ 1.77*a*t-b := by
    unfold a b
    linarith only [mul_nonneg (sub_nonneg.mpr h0) (sub_nonneg.mpr h.le),h,he]
  have m := mul_le_mul_of_nonneg_right hh (show 0 ≤ n*c by positivity)
  rcases le_or_gt n 0.852 with hu|hu
  · linarith only [m,small_radial hl hu hc hb]
  have hk : 0.08^2/12*n < 0.03*n-0.30*a := by unfold a; linarith only [hu]
  linarith only [m,mul_lt_mul_of_pos_right hk (sq_pos_of_pos hc),
    mul_nonneg hn.le (sq_nonneg (6*(1-n)-0.08*c))]

theorem fixed_003_shape {X : Four} (hx : ¬ Orbit 1 X)
    (h : Vhat 1 a b 3 0.03 X ≤ 0) : ¬ Shape03 X := by
  intro hs
  obtain ⟨hl,_,_,_,hc,_⟩ := Tangent.fixed_003_region hx h
  have hn := nn X
  have ht := Real.sqrt_nonneg (N X)
  have he := Real.sq_sqrt hn
  have hm := shape_linear hs he
  have hr := radial hl (abs_pos.mpr hc.ne) ht he (by rw [sq_abs]; exact Cone.cube_centered X)
  rw [sq_abs,abs_of_neg hc] at hr
  rw [abs_of_neg hc] at hm
  simp only [Vhat,V,one_pow,mul_one,div_one] at h
  linarith only [hr,mul_le_mul_of_nonneg_left hm (show 0 ≤ a by norm_num [a]),
    mul_nonpos_of_nonneg_of_nonpos hn h]

theorem fixed_003_of_shape (h : ∀ X, Shape03 X) : ExactGround 1 (Vhat 1 a b 3 0.03) := by
  apply fixed_of_positive
  exact fun X hx => lt_of_not_ge fun he => fixed_003_shape hx he (h X)

end MAAT.Benchmark
