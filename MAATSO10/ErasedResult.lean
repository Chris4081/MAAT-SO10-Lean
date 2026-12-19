import MAATSO10.ErasedProducts

/-! Improved global bounds after deleting the last axis in the eigenframe. -/
noncomputable section
namespace MAAT.Cone
open Fock Heavy
open scoped Matrix
set_option maxHeartbeats 2600000

lemma erased_axes {X : Four} (h : Nearest 1 X (X₀ 1)) :
    ∃ t w, AxisData (N X) ((X first)^2) (D X) (wedgeSq X) t ∧
      AxisProfile (N X) (wedgeSq X) t w ∧
      2*wedgeSq X ≤ D X+(4*N X+6*t 0-8*t 9)*t 9 := by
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
  refine ⟨t,w,⟨ht,hu,hl,sum,?_,s,v,?_,?_,?_,?_⟩,pr,bound⟩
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

lemma erased_floor {n p r z D W : ℝ} (h : NinthData n p r z D W)
    (bounds : ∃ t w, AxisData n (r^2) D W t ∧ AxisProfile n W t w ∧
        2*W ≤ D+(4*n+6*t 0-8*t 9)*t 9) (hr : r^2 ≤ 0.36*n) :
    1.81*n^2 ≤ p := by
  obtain ⟨t,_,s,_,hc⟩ := bounds
  have m (i j : Axis) (hij : i ≤ j) : t j ≤ t i := s.ord hij
  have hs := h.sharp
  have hd := h.defect
  rw [h.identity] at hd ⊢
  rw [s.pur] at hc hs hd ⊢
  rcases le_or_gt (r^2) (0.29*n) with l|l
  · exact erased_low n _ _ _ _ _ _ _ _ _ _ _ W s.total s.hi
      (m 0 1 (by decide)) (m 1 2 (by decide)) (m 2 3 (by decide)) (m 3 4 (by decide))
      (m 4 5 (by decide)) (m 5 6 (by decide)) (m 6 7 (by decide)) (m 7 8 (by decide))
      (m 8 9 (by decide)) s.lo s.first3 s.first5 (by rw [zero_mul]; exact sq_nonneg _) l s.cap s.six hc hs
  · exact erased_mid n _ _ _ _ _ _ _ _ _ _ _ W s.total s.hi
      (m 0 1 (by decide)) (m 1 2 (by decide)) (m 2 3 (by decide)) (m 3 4 (by decide))
      (m 4 5 (by decide)) (m 5 6 (by decide)) (m 6 7 (by decide)) (m 7 8 (by decide))
      (m 8 9 (by decide)) s.lo s.first3 s.first5 l.le hr s.cap s.six hc hs hd

theorem erased_nearest {X x : Four} (hx : Nearest 1 X x) :
    (dot X x)^2 ≤ 0.36*N X → 1.81*(N X)^2 ≤ P X := by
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
  exact erased_floor (ninth_frame hc) (erased_axes hc)

end MAAT.Cone

namespace MAAT.Benchmark.Deletion
open Heavy
set_option maxHeartbeats 2400000

def Envelope (n L : ℝ) := L ≤ 8/1.256+2*n/9 ∨ L ≤ 1/(4*0.038)

lemma radius {n p r L : ℝ} (h : Envelope n L)
    (sp : r^2 ≤ 0.36*n → 1.81*n^2 ≤ p) (hf : 8*r^2*(n-r^2) ≤ p)
    (he : 3*(n-1)^2+a*p ≤ b^2*L) :
    0.5929 < r^2 := by
  unfold a b at he
  have low : p < 1.81*n^2 := by
    by_contra! h1
    rcases h with h|h
    · linarith only [he,h1,h,sq_nonneg (n-0.95277),sq_nonneg (n-0.95279)]
    · linarith only [he,h1,h,sq_nonneg (n-0.95200),sq_nonneg (n-0.95202)]
  have l : 0.36*n < r^2 := by
    by_contra! hl
    linarith only [low,sp hl]
  have big : 0.64*n ≤ r^2 := by
    by_contra! hu
    linarith only [low,hf,mul_pos (sub_pos.mpr l) (sub_pos.mpr hu),sq_nonneg n]
  by_contra! hu
  have m := mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ r^2+0.5929-n by linarith only [hu,big])
  rcases h with h|h <;>
    linarith only [he,h,hf,m,sq_nonneg (n-0.93),sq_nonneg (n-0.94)]

theorem positive {n p c r d k L : ℝ} (hp : 0 < p)
    (s : Cone.Six n p c r d) (sp : r^2 ≤ 0.36*n → 1.81*n^2 ≤ p)
    (h : Envelope n L) (hL : 0 < L) (hk : 1 ≤ 4*k*L) :
    0 < 3*(n-1)^2+a*p+b*c+k*c^2 := by
  by_contra! he
  have hc : 3*(n-1)^2+a*p ≤ b^2*L := by
    linarith only [he,Tangent.completion hL hk c b]
  have hf : 8*r^2*(n-r^2) ≤ p := by
    rw [show n-r^2=d^2 by linarith only [s.split]]
    exact s.floor
  have hi := radius h sp hf hc
  have small : n ≤ 1.175 := by
    by_contra! hbig
    have low : p ≤ 0.65 := by
      unfold a b at hc
      rcases h with h|h <;> linarith only [h,hc,hbig,sq_nonneg (n-1.175)]
    have dd : d^2 ≤ 0.16 := by
      linarith only [s.floor,low,mul_nonneg (sub_nonneg.mpr hi.le) (sq_nonneg d)]
    have hr : 1 ≤ r := by
      by_contra! h1
      linarith only [hbig,dd,s.split,mul_nonneg (sub_nonneg.mpr h1.le) s.hr,h1]
    have hd : d ≤ 0.4 := by linarith only [dd,sq_nonneg (d-0.4)]
    have hrd : 3*r+5.59*d ≤ 5.6*r^2 := by linarith only [hd,hr,sq_nonneg (r-1)]
    have cc : |c| ≤ 0.7*p := by
      linarith only [s.cube,mul_le_mul_of_nonneg_right hrd (sq_nonneg d),s.floor]
    have kk : 0 ≤ k := by
      by_contra! hh
      linarith only [hk,mul_neg_of_neg_of_pos hh hL]
    unfold a b at he
    linarith only [he,neg_le_abs c,cc,low,hbig,sq_nonneg (n-1.175),mul_nonneg kk (sq_nonneg c)]
  have km : 0.0377 ≤ k := by
    by_contra! ht
    have hm := mul_lt_mul_of_pos_right ht hL
    rcases h with h|h <;> linarith only [hm,small,h,hk]
  have e := Nine.large hp s.hr s.hd s.split s.floor s.cube s.residual hi km
  rw [sq_abs] at e
  unfold a b at he
  linarith only [e,he,hp,neg_le_abs c,abs_nonneg c]

theorem upper_positive (X : Four) (hx : ¬ Orbit 1 X) : 0 < W 1.256 X := by
  rcases ((quartic_bounds X).2.trans (quartic_bounds X).1).eq_or_lt with h|h
  · exact zero_case hx h.symm _
  obtain ⟨x,d,near,s⟩ := Cone.seven_geometry X
  rw [expansion]
  have hn := nn X
  apply positive h s.toSix (Cone.erased_nearest near) (L := 8/1.256+2*N X/9) (Or.inl le_rfl) (by positivity)
  apply le_of_eq
  unfold K
  field_simp
  ring

theorem strict_upper : star < 1.256 :=
  (exact_threshold (by norm_num)).mp
    (high_of_positive (by norm_num : (0:ℝ)<6) (by norm_num) upper_positive)

theorem interval :
    0.76453729957994237228 < Ray.critical ∧ Ray.critical ≤ star ∧ star < 1.256 :=
  ⟨Ray.critical_bounds.1,Ray.critical_le_star,strict_upper⟩

theorem two_field {k : ℝ} (hk : 1.256 ≤ k) :
    ExactPair 1 (energy 1 0.08355109347883612 0.14786264428575807 3 6 3 k) :=
  upper_side (strict_upper.trans_le hk)

theorem constant {k : ℝ} (hk : 0.038 ≤ k) :
    ExactGround 1 (Vhat 1 0.08355109347883612 0.14786264428575807 3 k) := by
  apply fixed_of_positive
  intro X hx
  rcases ((quartic_bounds X).2.trans (quartic_bounds X).1).eq_or_lt with h|h
  · exact fixed_zero hx h.symm k
  obtain ⟨x,d,near,s⟩ := Cone.seven_geometry X
  simp only [Vhat,V,one_pow,mul_one,div_one]
  exact positive h s.toSix (Cone.erased_nearest near) (L := 1/(4*0.038)) (Or.inr le_rfl)
    (by norm_num) (by linarith only [hk])

end MAAT.Benchmark.Deletion
