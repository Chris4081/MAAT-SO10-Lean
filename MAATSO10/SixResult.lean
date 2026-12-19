import MAATSO10.SixGeometry
import MAATSO10.SharpStrict

/-! The two-field and constant-coefficient questions are distinct. -/
noncomputable section
namespace MAAT.Benchmark
open Heavy
set_option maxHeartbeats 1500000

theorem six_positive {k : ℝ} (hk : 33/20 ≤ k) (X : Four) (hx : ¬ Orbit 1 X) :
    0 < W k X := by
  rcases ((quartic_bounds X).2.trans (quartic_bounds X).1).eq_or_lt with h|h
  · exact zero_case hx h.symm k
  obtain ⟨x,d,_,s⟩ := Cone.six_geometry X
  have he := Sixth.benchmark _ _ _ _ _ k (nn X) h s.hr s.hd s.split
    s.shadow s.floor s.cube s.residual hk
  rw [expansion]
  norm_num [K,a,b] at he ⊢
  rw [mul_comm k 9]
  exact he

theorem six_ground {k : ℝ} (hk : 33/20 ≤ k) :
    ExactPair 1 (energy 1 0.08355109347883612 0.14786264428575807 3 6 3 k) :=
  high_of_positive (by norm_num) (by linarith only [hk]) (six_positive hk)

theorem six_upper : star < 33/20 :=
  (exact_threshold (by norm_num)).mp (six_ground le_rfl)

lemma fixed_zero {X : Four} (hx : ¬ Orbit 1 X) (hp : P X = 0) (k : ℝ) :
    0 < Vhat 1 a b 3 k X := by
  have hc := (zero_P hp).2
  have h := zero_case hx hp 1
  rw [expansion,hc] at h
  simpa only [Vhat,V,one_pow,mul_one,div_one,hc,zero_pow (by decide : 2 ≠ 0),mul_zero]
    using h

theorem fixed_of_positive {k : ℝ} (h : ∀ X, ¬ Orbit 1 X → 0 < Vhat 1 a b 3 k X) :
    ExactGround 1 (Vhat 1 a b 3 k) := by
  intro X
  constructor
  · intro hm
    by_contra hn
    have le := hm (X₀ 1)
    rw [orbit_zero _ _ _ _ _ (reference_mem 1)] at le
    exact (not_lt.mpr le) (h X hn)
  · intro hx Y
    rw [orbit_zero _ _ _ _ _ hx]
    by_cases hy : Orbit 1 Y
    · exact (orbit_zero _ _ _ _ _ hy).symm.le
    · exact (h Y hy).le

theorem fixed_twentieth {k : ℝ} (hk : 1/20 ≤ k) :
    ExactGround 1 (Vhat 1 a b 3 k) := by
  apply fixed_of_positive
  intro X hx
  rcases ((quartic_bounds X).2.trans (quartic_bounds X).1).eq_or_lt with h|h
  · exact fixed_zero hx h.symm k
  obtain ⟨x,d,_,s⟩ := Cone.six_geometry X
  simp only [Vhat,V,one_pow,mul_one,div_one]
  have hi := mul_le_mul_of_nonneg_right hk (sq_nonneg (C X))
  by_cases hn : 0.7 ≤ N X
  · have he := Sixth.positive _ _ |C X| _ _ (1/20) (nn X) h s.hr s.hd s.split
      s.shadow s.floor s.cube s.residual (by linarith only [hn])
    rw [sq_abs] at he
    unfold a b
    linarith only [he,h,hi,neg_le_abs (C X),abs_nonneg (C X)]
  unfold a b
  linarith only [h,hi,lt_of_not_ge hn,sq_nonneg (N X-0.7),
    sq_nonneg (C X+10*0.14786264428575807)]

theorem fixed_005 :
    ExactGround 1 (Vhat 1 0.08355109347883612 0.14786264428575807 3 0.05) :=
  fixed_twentieth (by norm_num)

/-- A scalar tuple is not a four-form. This refutes sufficiency of the
six bounds at 3/100 and does not refute the field-space claim. -/
theorem six_insufficient_003 :
    let n : ℝ := 1
    let r : ℝ := 3/5
    let d : ℝ := 4/5
    let p : ℝ := 2
    let c : ℝ := -2
    Cone.Six n p c r d ∧ 0 < p ∧ 3*(n-1)^2+a*p+b*c+0.03*c^2 < 0 := by
  dsimp
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩ <;> norm_num [a,b,max_def]

end MAAT.Benchmark
