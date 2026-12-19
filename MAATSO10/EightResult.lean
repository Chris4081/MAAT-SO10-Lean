import MAATSO10.EightCost

/-! Full benchmark after the spectral restriction. Only the two projection
bounds on the ordered spectrum and a subset of the previous estimates
are needed for the new global upper bounds. -/
noncomputable section
namespace MAAT.Benchmark.Eight
open Heavy
set_option maxHeartbeats 2400000

def Envelope (n L : ℝ) := L ≤ 8/1.376+2*n/9 ∨ L ≤ 1/(4*0.04147)

lemma radius {n p r L : ℝ} (h : Envelope n L)
    (sp : Cone.eighthBound n p r) (hf : 8*r^2*(n-r^2) ≤ p)
    (he : 3*(n-1)^2+a*p ≤ b^2*L) :
    0.6561 < r^2 := by
  unfold a b at he
  have low : p < 1.65*n^2 := by
    by_contra! h1
    rcases h with h|h
    · linarith only [he,h1,h,sq_nonneg (n-0.95683),sq_nonneg (n-0.95684)]
    · linarith only [he,h1,h,sq_nonneg (n-0.95606),sq_nonneg (n-0.95607)]
  have l : 0.3*n < r^2 := by
    by_contra! hl
    linarith only [low,sp.2 (by linarith only [hl])]
  have big : 0.7*n ≤ r^2 := by
    by_contra! hu
    linarith only [low,hf,mul_pos (sub_pos.mpr l) (sub_pos.mpr hu),sq_nonneg n]
  by_contra! hu
  have m := mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ r^2+0.6561-n by linarith only [hu,big])
  rcases h with h|h <;>
    linarith only [he,h,hf,m,sq_nonneg (n-0.92),sq_nonneg (n-0.94)]

theorem positive {n p c r d k L : ℝ} (hp : 0 < p)
    (s : Cone.Six n p c r d) (sp : Cone.eighthBound n p r)
    (h : Envelope n L) (hL : 0 < L) (hk : 1 ≤ 4*k*L) :
    0 < 3*(n-1)^2+a*p+b*c+k*c^2 := by
  by_contra! he
  have hc : 3*(n-1)^2+a*p ≤ b^2*L := by
    linarith only [he,Tangent.completion hL hk c b]
  have hu : n ≤ 1.23 := by
    by_contra! hh
    unfold a b at hc
    rcases h with h|h <;> linarith only [h,hc,hp,hh,sq_nonneg (n-1.23)]
  have hf : 8*r^2*(n-r^2) ≤ p := by
    rw [show n-r^2=d^2 by linarith only [s.split]]
    exact s.floor
  have hi := radius h sp hf hc
  have km : 0.041 ≤ k := by
    by_contra! ht
    have hm := mul_lt_mul_of_pos_right ht hL
    rcases h with h|h <;> linarith only [hm,hu,h,hk]
  have e := large hp s.hr s.hd s.split s.floor s.cube s.residual hi km
  rw [sq_abs] at e
  unfold a b at he
  linarith only [e,he,hp,neg_le_abs c,abs_nonneg c]

theorem upper_positive (X : Four) (hx : ¬ Orbit 1 X) : 0 < W 1.376 X := by
  rcases ((quartic_bounds X).2.trans (quartic_bounds X).1).eq_or_lt with h|h
  · exact zero_case hx h.symm _
  obtain ⟨x,d,_,s,sp⟩ := Cone.eight_geometry X
  rw [expansion]
  have hn := nn X
  apply positive h s.toSix sp (L := 8/1.376+2*N X/9) (Or.inl le_rfl) (by positivity)
  apply le_of_eq
  unfold K
  field_simp
  ring

theorem strict_upper : star < 1.376 :=
  (exact_threshold (by norm_num)).mp
    (high_of_positive (by norm_num : (0:ℝ)<6) (by norm_num) upper_positive)

theorem interval :
    0.76453729957994237228 < Ray.critical ∧ Ray.critical ≤ star ∧ star < 1.376 :=
  ⟨Ray.critical_bounds.1,Ray.critical_le_star,strict_upper⟩

theorem two_field {k : ℝ} (hk : 1.376 ≤ k) :
    ExactPair 1 (energy 1 0.08355109347883612 0.14786264428575807 3 6 3 k) :=
  upper_side (strict_upper.trans_le hk)

theorem constant {k : ℝ} (hk : 0.04147 ≤ k) :
    ExactGround 1 (Vhat 1 0.08355109347883612 0.14786264428575807 3 k) := by
  apply fixed_of_positive
  intro X hx
  rcases ((quartic_bounds X).2.trans (quartic_bounds X).1).eq_or_lt with h|h
  · exact fixed_zero hx h.symm k
  obtain ⟨x,d,_,s,sp⟩ := Cone.eight_geometry X
  simp only [Vhat,V,one_pow,mul_one,div_one]
  exact positive h s.toSix sp (L := 1/(4*0.04147)) (Or.inr le_rfl)
    (by norm_num) (by linarith only [hk])

/-- Raising just p from 1.7 to 1.8 defeats the eight scalar tests at 0.03.
No four-form is asserted to realize this witness. -/
theorem remaining_003 :
    let d := Real.sqrt (319/400)
    Cone.Seven 1 (9/5) (-2) (9/20) d (3/4) ∧
    Cone.eighthBound 1 (9/5) (9/20) ∧
    a*(9/5)+b*(-2)+0.03*(-2)^2 < 0 := by
  let d := Real.sqrt (319/400)
  have old : Cone.Seven 1 (17/10) (-2) (9/20) d (3/4) := Cone.second_scalar.1
  have hs : d^2 = 319/400 := Real.sq_sqrt (by norm_num)
  change Cone.Seven 1 (9/5) (-2) (9/20) d (3/4) ∧ _
  refine ⟨⟨⟨old.hr,old.hd,old.split,?_,?_,old.cube,?_,?_⟩,old.z_bound,?_⟩,?_,?_⟩ <;>
    norm_num [Cone.seventhBound,Cone.eighthBound,hs,max_def,a,b]

end MAAT.Benchmark.Eight
