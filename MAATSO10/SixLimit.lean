import MAATSO10.SixTangent
import MAATSO10.CayleyAngular

/-! Full field-space theorems and a pair of rational witnesses locating
the limits of the scalar relaxation. -/
noncomputable section
namespace MAAT.Benchmark.Tangent
open Heavy
set_option maxHeartbeats 2400000

theorem upper_positive (X : Four) (hx : ¬ Orbit 1 X) : 0 < W 1.62236 X := by
  rcases ((quartic_bounds X).2.trans (quartic_bounds X).1).eq_or_lt with h|h
  · exact zero_case hx h.symm _
  obtain ⟨x,d,_,s⟩ := Cone.six_geometry X
  rw [expansion]
  have hn := nn X
  apply positive hn h s (L := 8/1.62236+2*N X/9) (Or.inl le_rfl) (by positivity)
  apply le_of_eq
  unfold K
  field_simp
  ring

theorem strict_upper : star < 1.62236 :=
  (exact_threshold (by norm_num)).mp
    (high_of_positive (by norm_num : (0:ℝ)<6) (by norm_num) upper_positive)

theorem interval :
    0.76453729957994237228 < Ray.critical ∧ Ray.critical ≤ star ∧ star < 1.62236 :=
  ⟨Ray.critical_bounds.1,Ray.critical_le_star,strict_upper⟩

theorem two_field {k : ℝ} (hk : 1.62236 ≤ k) :
    ExactPair 1 (energy 1 0.08355109347883612 0.14786264428575807 3 6 3 k) :=
  upper_side (strict_upper.trans_le hk)

theorem constant {k : ℝ} (hk : 0.048587 ≤ k) :
    ExactGround 1 (Vhat 1 0.08355109347883612 0.14786264428575807 3 k) := by
  apply fixed_of_positive
  intro X hx
  rcases ((quartic_bounds X).2.trans (quartic_bounds X).1).eq_or_lt with h|h
  · exact fixed_zero hx h.symm k
  obtain ⟨x,d,_,s⟩ := Cone.six_geometry X
  simp only [Vhat,V,one_pow,mul_one,div_one]
  exact positive (nn X) h s (L := 1/(4*0.048587)) (Or.inr le_rfl)
    (by norm_num) (by linarith only [hk])

theorem limit_two :
    let r : ℝ := 0.46124363
    let d : ℝ := 0.86723438
    let n := r^2+d^2
    let p := 5*n*(2*n-4*r^2)/4
    let c : ℝ := -1.47786401
    Cone.Six n p c r d ∧ 0 < p ∧
      3*(n-1)^2+a*p+b*c+K 1.62234 n*c^2 < -0.00000029 := by
  dsimp
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩ <;> norm_num [K,a,b,max_def]

theorem limit_fixed :
    let r : ℝ := 0.4610512
    let d : ℝ := 0.86691495
    let n := r^2+d^2
    let p := 5*n*(2*n-4*r^2)/4
    let c : ℝ := -1.47771462
    Cone.Six n p c r d ∧ 0 < p ∧
      3*(n-1)^2+a*p+b*c+0.048586*c^2 < -0.00000108 := by
  dsimp
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩ <;> norm_num [a,b,max_def]

theorem fixed_003_region {X : Four} (hx : ¬ Orbit 1 X)
    (h : Vhat 1 a b 3 0.03 X ≤ 0) :
    0.753 < N X ∧ N X < 1.247 ∧ 0 < P X ∧ P X < 2.181 ∧ C X < 0 ∧ ¬ Ray.Angular X := by
  have hp := (quartic_bounds X).2.trans (quartic_bounds X).1
  have hpp : 0 < P X := hp.lt_of_ne (fun he => (fixed_zero hx he.symm _).not_ge h)
  simp only [Vhat,V,one_pow,mul_one,div_one] at h
  have g : 3*(N X-1)^2+a*P X ≤ b^2/(4*0.03) := by
    unfold b at h ⊢
    linarith only [h,sq_nonneg (C X + 0.14786264428575807/(2*0.03))]
  have ha : 0 < a := by norm_num [a]
  have hb : 0 < b := by norm_num [b]
  have hc : C X < 0 := by
    by_contra! hh
    exact (not_lt.mpr h) (by positivity)
  refine ⟨?_,?_,hpp,?_,hc,?_⟩
  · unfold b at g
    by_contra! h1
    linarith only [g,mul_pos ha hpp,h1,sq_nonneg (N X-0.753)]
  · unfold b at g
    by_contra! h1
    linarith only [g,mul_pos ha hpp,h1,sq_nonneg (N X-1.247)]
  · unfold a b at g
    linarith only [g,sq_nonneg (N X-1)]
  intro hang
  have hw := Ray.angular_nonneg hang
  rw [expansion] at hw
  have hK : K Ray.critical (N X) < 0.03 := by
    have hn := nn X
    have ht := Ray.critical_pos
    have hu := Ray.critical_bounds.2
    unfold Ray.hi at hu
    unfold K
    rw [div_lt_iff₀ (by positivity)]
    linarith only [hu,mul_nonneg ht.le hn]
  linarith only [h,hw,mul_lt_mul_of_pos_right hK (sq_pos_of_ne_zero hc.ne)]

end MAAT.Benchmark.Tangent
