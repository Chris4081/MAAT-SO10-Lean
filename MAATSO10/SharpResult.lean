import MAATSO10.SharpScalar
/-! Global bound in the actual field space and two tests of the scalar relaxation. -/
noncomputable section
namespace MAAT.Benchmark.Strong
open Heavy
set_option maxHeartbeats 1500000

theorem upper : star ≤ top := by
  apply (reduced_threshold top_pos.le).mp
  intro x
  by_cases ho : Orbit 1 x
  · obtain ⟨hn,hc,hp⟩ := on_orbit ho
    simp [expansion,hn,hc,hp]
  rcases ((quartic_bounds x).2.trans (quartic_bounds x).1).eq_or_lt with h|h
  · exact (zero_case ho h.symm top).le
  obtain ⟨r,d,hr,hd,hs,hD,hP,hC⟩ := Cone.transfer_geometry x
  rw [expansion]
  exact nonneg (nn x) hr hd hs h hD hP hC

theorem bracket : 0.76453729957994237228 < Ray.critical ∧ Ray.critical ≤ star ∧
    star ≤ top ∧ top < 2.162442185333484 :=
  ⟨Ray.critical_bounds.1,Ray.critical_le_star,upper,top_bounds.2⟩

theorem sharp_ground {k : ℝ} (hk : 2.162442185333484 ≤ k) :
    ExactPair 1 (energy 1 0.08355109347883612 0.14786264428575807 3 6 3 k) :=
  upper_side (upper.trans_lt (top_bounds.2.trans_le hk))

/-- The earlier maximizing tuple obeyed even the tighter cubic condition.
It violates the new lower bound on P from the exterior square. -/
theorem old_tuple :
    let n := Relax.center
    let r := Real.sqrt (n/8)
    let d := Real.sqrt (7*n/8)
    let p := 7/8*n^2
    n = r^2+d^2 ∧ n*d^2 = p ∧ 4*p < 5*n*d^2 ∧ 8*r^2*d^2 = p ∧
      |Relax.sampleC| ≤ 3*r*d^2 + 5.59*d^3 := by
  dsimp only
  have hn : 0.97 < Relax.center := by norm_num [Relax.center,a,b]
  have hn0 : 0 < Relax.center := by linarith
  have hr := Real.sqrt_nonneg (Relax.center/8)
  have hd := Real.sqrt_nonneg (7*Relax.center/8)
  have hr2 := Real.sq_sqrt (show 0 ≤ Relax.center/8 by positivity)
  have hd2 := Real.sq_sqrt (show 0 ≤ 7*Relax.center/8 by positivity)
  have hl : 0.9 ≤ Real.sqrt (7*Relax.center/8) := by nlinarith
  have cs : |Relax.sampleC| < 1 := by norm_num [Relax.sampleC,Relax.top,Relax.center,a,b]
  rw [hr2,hd2]
  refine ⟨by ring,by ring,?_,by ring,?_⟩
  · linarith only [pow_pos hn0 2]
  · linarith only [cs,show 0 ≤ 3*Real.sqrt (Relax.center/8)*(7*Relax.center/8) by positivity,
      pow_le_pow_left₀ (by norm_num) hl 3]

theorem old_obstruction_excluded {n p c : ℝ} (hn : 0 ≤ n) (hp : 0 < p)
    (h : 3*(n-1)^2+a*p+b*c+K (12/5) n*c^2 ≤ 0) :
    ¬ ∃ (r d : ℝ), 0 ≤ r ∧ 0 ≤ d ∧ n = r^2+d^2 ∧ 5*n*d^2 ≤ 4*p ∧
      8*r^2*d^2 ≤ p ∧ |c| ≤ 3*r*d^2+5.59*d^3 := by
  rintro ⟨r,d,hr,hd,hs,hD,hP,hC⟩
  have he := Transfer.benchmark _ _ _ _ _ (12/5) hn hp hr hd hs hD hP hC le_rfl
  norm_num [K,a,b] at h he
  exact not_lt_of_ge h he

def sampleC := -2*b*(8/top+2*center/9)

theorem scalar_limit :
    ∃ (n p c r d : ℝ), 0 ≤ n ∧ 0 ≤ r ∧ 0 ≤ d ∧ n = r^2+d^2 ∧ 0 < p ∧
      5*n*d^2 = 4*p ∧ 8*r^2*d^2 = p ∧ |c| ≤ 3*r*d^2+5.59*d^3 ∧
      3*(n-1)^2+a*p+b*c+K top n*c^2 = 0 ∧
      ∀ k, 0 ≤ k → k < top → 3*(n-1)^2+a*p+b*c+K k n*c^2 < 0 := by
  let r := Real.sqrt (5*center/32)
  let d := Real.sqrt (27*center/32)
  have hn : 0.97 < center := by norm_num [center,a,b]
  have hn0 : 0 < center := by linarith
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hr2 : r^2 = 5*center/32 := Real.sq_sqrt (by positivity)
  have hd2 : d^2 = 27*center/32 := Real.sq_sqrt (by positivity)
  have cs : -1.2 < sampleC ∧ sampleC < 0 := by
    constructor <;> norm_num [sampleC,top,center,a,b]
  have hz : 3*(center-1)^2+a*(135/128*center^2)+b*sampleC+K top center*sampleC^2 = 0 := by
    norm_num [K,sampleC,top,center,a,b]
  refine ⟨center,135/128*center^2,sampleC,r,d,hn0.le,hr,hd,?_,by positivity,?_,?_,?_,hz,?_⟩
  · rw [hr2,hd2]; ring
  · rw [hd2]; ring
  · rw [hr2,hd2]; ring
  · have hs : 0.9 ≤ d := by nlinarith
    rw [abs_of_neg cs.2]
    linarith only [cs.1,pow_le_pow_left₀ (by norm_num) hs 3,show 0 ≤ 3*r*d^2 by positivity]
  intro k hk hk'
  have ht := top_pos
  have hm : K k center < K top center := by
    unfold K
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    linarith only [hk']
  linarith only [hz,mul_lt_mul_of_pos_right hm (sq_pos_of_ne_zero cs.2.ne)]

end MAAT.Benchmark.Strong
