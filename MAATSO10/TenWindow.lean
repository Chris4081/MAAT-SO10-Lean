import MAATSO10.TenResult

/-! Large overlap in the fixed examples. The witnesses g are slopes
for a lower bound on the radial square. All intervals are closed at the join. -/
noncomputable section
namespace MAAT.Benchmark.Ten.Window
open Heavy
set_option maxHeartbeats 3200000

lemma cost (r d u : ℝ) (hr : 0.84 ≤ r) (hu : 0 ≤ u) (hd : u^2 ≤ 15*d^2) :
    ∃ g : ℝ, 0 < g*(1-r^2-d^2)-g^2/12*d^2+0.0835*(8*r^2+7/85*u^2)
      -0.148*(3*r+u)+0.03*d^2*(3*r+u)^2 := by
  rcases le_or_gt u 0.95 with h|u1
  · refine ⟨0.18,?_⟩
    have low : 0.18+0.18^2/12 ≤ 0.03*(3*r+u)^2 := by
      linarith only [hr,hu,sq_nonneg (3*r+u-2.52)]
    linarith only [hr,h,sq_nonneg (r-0.84),sq_nonneg (u-0.95),
      mul_le_mul_of_nonneg_right low (sq_nonneg d)]
  rcases le_or_gt u 1.25 with h|u2
  · refine ⟨0.30,?_⟩
    have low : 0.30+0.30^2/12 ≤ 0.03*(3*r+u)^2 := by
      linarith only [hr,u1,sq_nonneg (3*r+u-3.47)]
    linarith only [hr,h,sq_nonneg (r-0.84),sq_nonneg (u-1.25),
      mul_le_mul_of_nonneg_right low (sq_nonneg d)]
  refine ⟨0.41,?_⟩
  have poly : 0 < 0.2189 - 0.148*u + 0.0835*7/85*u^2 +
      (u^2/15)*(0.03*(3*0.84+u)^2-(0.41+0.41^2/12)) := by
    linarith only [hu,sq_nonneg (u-1.989),mul_nonneg hu (sq_nonneg (u-1.989)),
      sq_nonneg (u^2-1.989^2),sq_nonneg (u-1.989+0.05),sq_nonneg (u-1.989-0.05)]
  have hh : 0 ≤ 0.03*(3*0.84+u)^2-(0.41+0.41^2/12) := by
    linarith only [u2,sq_nonneg (u-1.25)]
  linarith only [sq_nonneg (r-0.222/0.258),poly,mul_le_mul_of_nonneg_right hd hh,
    mul_le_mul_of_nonneg_left (Eight.shift (by norm_num) hr hu) (sq_nonneg d)]

lemma large {n p c r d K : ℝ} (hp : 0 < p) (hd : 0 ≤ d)
    (hs : n = r^2+d^2) (hP : 8*r^2*d^2 ≤ p) (hC : c ≤ 3*r*d^2+3.85*d^3)
    (h5 : 7*(max 0 (c-3*r*d^2))^2 ≤ 85*d^2*(p-8*r^2*d^2))
    (hR : 0.84 ≤ r) (km : 0.03 ≤ K) :
    0 < 3*(n-1)^2+0.0835*p-0.148*c+K*c^2 := by
  by_contra! E
  have r8 : 0.84 ≤ r := by
    exact hR
  have bd := mul_le_mul_of_nonneg_right km (sq_nonneg c)
  by_cases small : c ≤ 3*r*d^2
  · have hh : 3*r ≤ 0.54*8*r^2 := by
      linarith only [r8,sq_nonneg (r-0.84)]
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


/-- A nonpositive point outside the prescribed orbit for the open K=0.03
case must satisfy *all* four strict restrictions, for every nearest blade. -/
theorem necessary {X x : Four} (hx : ¬ Orbit 1 X) (near : Nearest 1 X x)
    (h : Vhat 1 a b 3 0.03 X ≤ 0) :
    0.75 < N X ∧ N X < 1.25 ∧ P X < 2.322*(N X)^2 ∧ dot X x < 0.84 := by
  have hp := (quartic_bounds X).2.trans (quartic_bounds X).1
  have hpp : 0 < P X := hp.lt_of_ne (fun he => (fixed_zero hx he.symm _).not_ge h)
  simp only [Vhat,V,one_pow,mul_one,div_one] at h
  have comp : 3*(N X-1)^2+a*P X ≤ b^2*(1/(4*0.03)) := by
    linarith only [h,Tangent.completion (L:=1/(4*0.03)) (K:=0.03) (by norm_num) (by norm_num) (C X) b]
  unfold a b at comp h
  refine ⟨?_,?_,?_,?_⟩
  · by_contra! hu
    linarith only [hu,comp,hpp,sq_nonneg (N X-0.75)]
  · by_contra! hu
    linarith only [hu,comp,hpp,sq_nonneg (N X-1.25)]
  · by_contra! hu
    linarith only [hu,comp,sq_nonneg (N X-0.9392),sq_nonneg (N X-0.9394)]
  · by_contra! hu
    obtain ⟨d,s⟩ := Cone.seven_nearest near
    have e := large hpp s.hd s.split s.floor (Cone.cubic_cap near s.toSix) s.residual hu le_rfl
    rw [sq_abs] at e
    linarith only [h,e,hpp,neg_le_abs (C X),abs_nonneg (C X)]

end MAAT.Benchmark.Ten.Window
