import MAATSO10.SharpResult
/-! An actual field cannot saturate the scalar relaxation. Equality of the
normal floor forces the remaining four-form to have zero cubic invariant. -/
noncomputable section
namespace MAAT.Benchmark.Strong
open Heavy
set_option maxHeartbeats 1500000

theorem strict_small {n p c r d : ℝ} (hn : 0 ≤ n)
    (he : n = r^2 + d^2) (hd : 5*n*d^2 ≤ 4*p)
    (hs : 8*r^2*d^2 = p → |c| ≤ 3*r*d^2) (hl : r^2 ≤ 5*n/32) :
    0 < 3*(n-1)^2+a*p+b*c+K top n*c^2 := by
  by_contra! h
  have ha : 0 < a := by norm_num [a]
  have hf := small_overlap hn (by rw [show n-r^2=d^2 by linarith]; exact hd) hl
  have ht := mul_le_mul_of_nonneg_left hf ha.le
  have hj : 3*(n-1)^2+a*p ≤ loss n := by linarith only [h,square_bound n c hn]
  have hz : (3+135/128*a)*(n-center)^2 = 0 := by
    have hc : 0 < 3+135/128*a := by positivity
    linarith only [identity n,ht,hj,mul_nonneg hc.le (sq_nonneg (n-center))]
  have hh : n = center := by
    have hc : 0 < 3+135/128*a := by positivity
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left hc.ne'))
  have hpn : p = 135/128*n^2 := by
    apply le_antisymm _ hf
    apply le_of_mul_le_mul_left _ ha
    linarith only [identity n,hz,hj]
  have hn0 : 0 < n := by rw [hh]; norm_num [center,a,b]
  have hr2 : r^2 = 5*n/32 := by
    refine le_antisymm hl ?_
    apply le_of_mul_le_mul_left _ hn0
    linarith only [hpn,hd,congrArg (fun x : ℝ => n*x) he]
  have hd2 : d^2 = 27*n/32 := by linarith only [he,hr2]
  have hc := hs (by rw [hr2,hd2,hpn]; ring)
  have hn1 : n < 0.98 := by rw [hh]; norm_num [center,a,b]
  have hu : r < 0.4 := by nlinarith only [hr2,hn1]
  have hb : -1 ≤ c := by
    linarith only [neg_le_abs c,hc,mul_le_mul_of_nonneg_right hu.le (sq_nonneg d),hd2,hn1]
  rw [hpn,hh] at h
  unfold K top center a b at h
  linarith only [h,hb,sq_nonneg (c+1)]

theorem positive (x : Four) (hx : ¬ Orbit 1 x) : 0 < W top x := by
  rcases ((quartic_bounds x).2.trans (quartic_bounds x).1).eq_or_lt with h|h
  · exact zero_case hx h.symm top
  obtain ⟨r,d,hr,hd,he,hD,hP,hC,hs⟩ := Cone.joint_geometry x
  rw [expansion]
  rcases le_or_gt (r^2) (5*N x/32) with hl|hl
  · exact strict_small (nn x) he hD hs hl
  exact large_overlap (nn x) hr hd he h hl hP hC

theorem strict_upper : star < top :=
  (exact_threshold top_pos.le).mp
    (high_of_positive (by norm_num : (0:ℝ)<6) top_pos positive)

theorem exact_at_top {k : ℝ} (hk : top ≤ k) :
    ExactPair 1 (energy 1 0.08355109347883612 0.14786264428575807 3 6 3 k) :=
  upper_side (strict_upper.trans_le hk)

theorem final_interval :
    0.76453729957994237228 < Ray.critical ∧ Ray.critical ≤ star ∧
    star < top ∧ top < 2.162442185333484 :=
  ⟨Ray.critical_bounds.1,Ray.critical_le_star,strict_upper,top_bounds.2⟩

end MAAT.Benchmark.Strong
