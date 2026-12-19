import MAATSO10.ElevenProducts
import MAATSO10.TenWindow

/-! Improved global bounds using the three least occupied axes. -/
noncomputable section
namespace MAAT.Cone
open Fock Heavy
open scoped Matrix
set_option maxHeartbeats 2600000

lemma eleven_axes {X : Four} (h : Nearest 1 X (X₀ 1)) :
    ∃ t w, AxisData (N X) ((X first)^2) (D X) (wedgeSq X) t ∧
      AxisProfile (N X) (wedgeSq X) t w ∧
      2*wedgeSq X ≤ D X+(4*N X+6*t 0-8*t 9)*t 9 ∧
      wedgeSq X ≤ 4*N X*(t 7+t 8+t 9)-6/5*(t 7+t 8+t 9)^2 := by
  obtain ⟨g,hg,t,ht,he⟩ := ordered_axes X
  obtain ⟨s,v⟩ := spectrum_caps h hg he
  obtain ⟨sum,hd⟩ := diagonal_defect he
  have cut := codimension (changeAxes g X) 9
  have hu := (diagonal_bounds he 0).2
  have hl := (diagonal_bounds he 9).1
  have pr := profile (changeAxes g X)
  have heq : (fun i => T (changeAxes g X) i i) = t := by
    funext i
    change TM (changeAxes g X) i i = _
    rw [he,Matrix.diagonal_apply_eq]
  rw [oN _ hg,(change_data g hg X).2.2,heq] at pr
  have hj (i : Axis) : T (changeAxes g X) i i = t i := congrFun heq i
  simp only [hj] at cut
  rw [← hd,(change_data g hg X).2.2,oD g hg X,oN _ hg] at cut
  rw [oN _ hg] at hu sum
  rw [oD _ hg,oN _ hg] at hd
  simp only [mul_sub,← pow_two,Finset.sum_sub_distrib,← Finset.sum_mul,sum] at hd
  rw [sum_axes] at hd sum
  have er := erase_spectral (changeAxes g X) 9 he ht
  rw [oN _ hg,oD _ hg,(change_data g hg X).2.2] at er
  have bound : 2*wedgeSq X ≤ D X+(4*N X+6*t 0-8*t 9)*t 9 := by
    linarith only [er,(pr.2 9).2.2.1]
  let w := fun i => en (portion (changeAxes g X) i)
  refine ⟨t,w,⟨ht,hu,hl,sum,?_,s,v,?_,?_,?_,?_⟩,pr,bound,last_three hg he⟩
  · linarith only [hd]
  · linarith only [cut,(pr.2 9).2.2.1]
  · linarith only [(pr.2 0).2.2.1,(pr.2 0).2.2.2]
  · have hs : ∑ i, w i = 8*wedgeSq X := pr.1
    rw [sum_axes] at hs
    unfold w at hs
    linarith only [hs,(pr.2 0).2.1,(pr.2 1).2.1,(pr.2 2).2.1,(pr.2 3).2.1,
      (pr.2 4).2.1,(pr.2 5).2.1,(pr.2 6).2.2.1,(pr.2 7).2.2.1,
      (pr.2 8).2.2.1,(pr.2 9).2.2.1]
  · have hs : ∑ i, w i = 8*wedgeSq X := pr.1
    rw [sum_axes] at hs
    unfold w at hs
    linarith only [hs,(pr.2 0).2.1,(pr.2 1).2.1,(pr.2 2).2.1,(pr.2 3).2.1,
      (pr.2 4).2.1,(pr.2 5).2.1,(pr.2 6).2.1,(pr.2 7).2.2.1,(pr.2 8).2.2.1,
      (pr.2 9).2.2.1]

lemma eleven_floor {n p r z D W : ℝ} (h : NinthData n p r z D W)
    (bounds : ∃ t w, AxisData n (r^2) D W t ∧ AxisProfile n W t w ∧
        2*W ≤ D+(4*n+6*t 0-8*t 9)*t 9 ∧
        W ≤ 4*n*(t 7+t 8+t 9)-6/5*(t 7+t 8+t 9)^2)
    (cloud : ∀ t, -1 ≤ t → t ≤ 1 →
      4*(1+t)*W ≤ (7-t)*(D-4*(1-t^2)*r^2*(n-r^2)))
    (hr : r^2 ≤ 0.44*n) :
    1.962*n^2 ≤ p := by
  obtain ⟨t,_,s,_,hc,tr⟩ := bounds
  have m (i j : Axis) (hij : i ≤ j) : t j ≤ t i := s.ord hij
  have z45 := cloud 0.45 (by norm_num) (by norm_num)
  have q := cloud 0.25 (by norm_num) (by norm_num)
  have f := cloud 0.5 (by norm_num) (by norm_num)
  have k := cloud 0.75 (by norm_num) (by norm_num)
  rw [h.identity]
  rw [s.pur] at hc q f k z45 ⊢
  rcases le_or_gt (r^2) (0.22*n) with l|l0
  · exact eleven_0 n _ _ _ _ _ _ _ _ _ _ _ W s.total s.hi
      (m 0 1 (by decide)) (m 1 2 (by decide)) (m 2 3 (by decide)) (m 3 4 (by decide))
      (m 4 5 (by decide)) (m 5 6 (by decide)) (m 6 7 (by decide)) (m 7 8 (by decide))
      (m 8 9 (by decide)) s.lo s.first3 s.first5 (by rw [zero_mul]; exact sq_nonneg _) l s.cap s.six hc k tr
  rcases le_or_gt (r^2) (0.26*n) with l|l1
  · exact eleven_1 n _ _ _ _ _ _ _ _ _ _ _ W s.total s.hi
      (m 0 1 (by decide)) (m 1 2 (by decide)) (m 2 3 (by decide)) (m 3 4 (by decide))
      (m 4 5 (by decide)) (m 5 6 (by decide)) (m 6 7 (by decide)) (m 7 8 (by decide))
      (m 8 9 (by decide)) s.lo s.first3 s.first5 l0.le l s.cap s.six f tr
  rcases le_or_gt (r^2) (0.3*n) with l|l2
  · exact eleven_2 n _ _ _ _ _ _ _ _ _ _ _ W s.total s.hi
      (m 0 1 (by decide)) (m 1 2 (by decide)) (m 2 3 (by decide)) (m 3 4 (by decide))
      (m 4 5 (by decide)) (m 5 6 (by decide)) (m 6 7 (by decide)) (m 7 8 (by decide))
      (m 8 9 (by decide)) s.lo s.first3 s.first5 l1.le l s.cap s.six z45 tr
  exact eleven_3 n _ _ _ _ _ _ _ _ _ _ _ W s.total s.hi
      (m 0 1 (by decide)) (m 1 2 (by decide)) (m 2 3 (by decide)) (m 3 4 (by decide))
      (m 4 5 (by decide)) (m 5 6 (by decide)) (m 6 7 (by decide)) (m 7 8 (by decide))
      (m 8 9 (by decide)) s.lo s.first3 s.first5 l2.le hr s.cap hc q z45 tr

theorem eleven_nearest {X x : Four} (hx : Nearest 1 X x) :
    (dot X x)^2 ≤ 0.44*N X → 1.962*(N X)^2 ≤ P X := by
  obtain ⟨g,m⟩ := hx.1
  have hg := Matrix.mul_eq_one_comm.mp m.1
  have he : changeAxes g x = X₀ 1 := by
    apply op_injective
    have hu := lift_orth m.1
    rw [change_op,m.2.2,← mul_assoc,← mul_assoc,hu,one_mul,mul_assoc,hu,mul_one]
  have hc := change_nearest (by norm_num) hx hg
  rw [he] at hc
  have hh : dot X x = changeAxes g X first := by
    unfold dot
    rw [← change_dot g hg X x,he]
    simp [X₀,unit_single,Pi.single_apply]
  rw [hh,← oN g hg X,← oP g hg X]
  refine eleven_floor (ninth_frame hc) (eleven_axes hc) ?_
  intro t lo hi
  have data := scale_frame hc
  have test := data.family lo hi
  rw [data.split] at test
  exact test


end MAAT.Cone

namespace MAAT.Benchmark.Eleven
open Heavy
set_option maxHeartbeats 2400000

def Envelope (n L : ℝ) := L ≤ 8/1.16+2*n/9 ∨ L ≤ 1/(4*0.03517)

lemma radius {n p r L : ℝ} (h : Envelope n L)
    (sp : r^2 ≤ 0.44*n → 1.962*n^2 ≤ p) (hf : 8*r^2*(n-r^2) ≤ p)
    (he : 3*(n-1)^2+a*p ≤ b^2*L) :
    0.49 < r^2 ∧ 0.56*n ≤ r^2 := by
  unfold a b at he
  have low : p < 1.962*n^2 := by
    by_contra! h1
    rcases h with h|h
    · linarith only [he,h1,h,sq_nonneg (n-0.94895),sq_nonneg (n-0.94897)]
    · linarith only [he,h1,h,sq_nonneg (n-0.94818),sq_nonneg (n-0.94820)]
  have l : 0.44*n < r^2 := by
    by_contra! hl
    linarith only [low,sp hl]
  have big : 0.56*n ≤ r^2 := by
    by_contra! hu
    linarith only [low,hf,mul_pos (sub_pos.mpr l) (sub_pos.mpr hu),sq_nonneg n]
  refine ⟨?_,big⟩
  by_contra! hu
  have m := mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ r^2+0.49-n by linarith only [hu,big])
  rcases h with h|h <;>
    linarith only [he,h,hf,m,hu,big,sq_nonneg (n-0.875)]

theorem positive {n p c r d k L : ℝ} (hp : 0 < p)
    (s : Cone.Six n p c r d) (sp : r^2 ≤ 0.44*n → 1.962*n^2 ≤ p)
    (cube : |c| ≤ 3*r*d^2+3.85*d^3) (h : Envelope n L) (hL : 0 < L) (hk : 1 ≤ 4*k*L) :
    0 < 3*(n-1)^2+a*p+b*c+k*c^2 := by
  by_contra! he
  have hc : 3*(n-1)^2+a*p ≤ b^2*L := by
    linarith only [he,Tangent.completion hL hk c b]
  have hf : 8*r^2*(n-r^2) ≤ p := by
    rw [show n-r^2=d^2 by linarith only [s.split]]
    exact s.floor
  obtain ⟨hi,big⟩ := radius h sp hf hc
  have small : n ≤ 1.25 := by
    by_contra! hbig
    unfold a b at hc
    rcases h with h|h <;> linarith only [h,hc,hp,hbig,sq_nonneg (n-1.25)]
  have weak : 0.03 ≤ k := by
    by_contra! ht
    have hm := mul_lt_mul_of_pos_right ht hL
    rcases h with h|h <;> linarith only [hm,small,h,hk]
  have e : 0 < 3*(n-1)^2+0.0835*p-0.148*|c|+k*|c|^2 := by
    rcases le_or_gt n 1.1 with h1|h1
    · have km : 0.035 ≤ k := by
        by_contra! ht
        have hm := mul_lt_mul_of_pos_right ht hL
        rcases h with h|h <;> linarith only [hm,h1,h,hk]
      exact Ten.large hp s.hr s.hd s.split s.floor cube s.residual hi km
    have high : 0.84 ≤ r := by
      by_contra! h2
      have hu : r^2 ≤ 0.7056 := by linarith only [mul_le_mul_of_nonneg_right h2.le s.hr,h2]
      have m := mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ r^2+0.7056-n by linarith only [big,small])
      unfold a b at hc
      rcases h with h|h <;>
        linarith only [hc,h,hf,m,h1,sq_nonneg (n-1.1)]
    exact Ten.Window.large hp s.hd s.split s.floor cube s.residual high weak
  rw [sq_abs] at e
  unfold a b at he
  linarith only [e,he,hp,neg_le_abs c,abs_nonneg c]

theorem upper_positive (X : Four) (hx : ¬ Orbit 1 X) : 0 < W 1.16 X := by
  rcases ((quartic_bounds X).2.trans (quartic_bounds X).1).eq_or_lt with h|h
  · exact zero_case hx h.symm _
  obtain ⟨x,d,near,s⟩ := Cone.seven_geometry X
  rw [expansion]
  have hn := nn X
  apply positive h s.toSix (Cone.eleven_nearest near) (Cone.cubic_cap near s.toSix) (L := 8/1.16+2*N X/9) (Or.inl le_rfl) (by positivity)
  apply le_of_eq
  unfold K
  field_simp
  ring

theorem strict_upper : star < 1.16 :=
  (exact_threshold (by norm_num)).mp
    (high_of_positive (by norm_num : (0:ℝ)<6) (by norm_num) upper_positive)

theorem interval :
    0.76453729957994237228 < Ray.critical ∧ Ray.critical ≤ star ∧ star < 1.16 :=
  ⟨Ray.critical_bounds.1,Ray.critical_le_star,strict_upper⟩

theorem two_field {k : ℝ} (hk : 1.16 ≤ k) :
    ExactPair 1 (energy 1 0.08355109347883612 0.14786264428575807 3 6 3 k) :=
  upper_side (strict_upper.trans_le hk)

theorem constant {k : ℝ} (hk : 0.03517 ≤ k) :
    ExactGround 1 (Vhat 1 0.08355109347883612 0.14786264428575807 3 k) := by
  apply fixed_of_positive
  intro X hx
  rcases ((quartic_bounds X).2.trans (quartic_bounds X).1).eq_or_lt with h|h
  · exact fixed_zero hx h.symm k
  obtain ⟨x,d,near,s⟩ := Cone.seven_geometry X
  simp only [Vhat,V,one_pow,mul_one,div_one]
  exact positive h s.toSix (Cone.eleven_nearest near) (Cone.cubic_cap near s.toSix) (L := 1/(4*0.03517)) (Or.inr le_rfl)
    (by norm_num) (by linarith only [hk])

end MAAT.Benchmark.Eleven
