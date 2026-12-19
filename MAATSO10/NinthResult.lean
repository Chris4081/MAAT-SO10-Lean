import MAATSO10.NinthProducts
import MAATSO10.NinthCost

/-! Consequences in the full static models at the fixed parameters. -/
noncomputable section
namespace MAAT.Cone
set_option maxHeartbeats 2600000

theorem ninth_floor {n p r z D W : ℝ} (h : NinthData n p r z D W) (hr : r^2 ≤ 0.36*n) :
    1.804*n^2 ≤ p := by
  obtain ⟨t,_,s,_⟩ := h.axes
  have m (i j : Axis) (hij : i ≤ j) : t j ≤ t i := s.ord hij
  have hc := s.cut
  have hs := h.sharp
  have hd := h.defect
  rw [h.identity] at hd ⊢
  rw [s.pur] at hc hs hd ⊢
  rcases le_or_gt (r^2) (0.29*n) with l|l
  · exact nine_low n _ _ _ _ _ _ _ _ _ _ _ W s.total s.hi
      (m 0 1 (by decide)) (m 1 2 (by decide)) (m 2 3 (by decide)) (m 3 4 (by decide))
      (m 4 5 (by decide)) (m 5 6 (by decide)) (m 6 7 (by decide)) (m 7 8 (by decide))
      (m 8 9 (by decide)) s.lo s.first3 s.first5 (by rw [zero_mul]; exact sq_nonneg _) l s.cap s.six hc hs
  · exact nine_mid n _ _ _ _ _ _ _ _ _ _ _ W s.total s.hi
      (m 0 1 (by decide)) (m 1 2 (by decide)) (m 2 3 (by decide)) (m 3 4 (by decide))
      (m 4 5 (by decide)) (m 5 6 (by decide)) (m 6 7 (by decide)) (m 7 8 (by decide))
      (m 8 9 (by decide)) s.lo s.first3 s.first5 l.le hr s.cap s.six hc hs hd

end MAAT.Cone

namespace MAAT.Benchmark.Nine
open Heavy
set_option maxHeartbeats 2400000

def Envelope (n L : ℝ) := L ≤ 8/1.26+2*n/9 ∨ L ≤ 1/(4*0.0381)

lemma radius {n p r L : ℝ} (h : Envelope n L)
    (sp : r^2 ≤ 0.36*n → 1.804*n^2 ≤ p) (hf : 8*r^2*(n-r^2) ≤ p)
    (he : 3*(n-1)^2+a*p ≤ b^2*L) :
    0.5929 < r^2 := by
  unfold a b at he
  have low : p < 1.804*n^2 := by
    by_contra! h1
    rcases h with h|h
    · linarith only [he,h1,h,sq_nonneg (n-0.95292),sq_nonneg (n-0.95294)]
    · linarith only [he,h1,h,sq_nonneg (n-0.95215),sq_nonneg (n-0.95217)]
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
    (s : Cone.Six n p c r d) (sp : r^2 ≤ 0.36*n → 1.804*n^2 ≤ p)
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
  have km : 0.0377 ≤ k := by
    by_contra! ht
    have hm := mul_lt_mul_of_pos_right ht hL
    rcases h with h|h <;> linarith only [hm,hu,h,hk]
  have e := large hp s.hr s.hd s.split s.floor s.cube s.residual hi km
  rw [sq_abs] at e
  unfold a b at he
  linarith only [e,he,hp,neg_le_abs c,abs_nonneg c]

theorem upper_positive (X : Four) (hx : ¬ Orbit 1 X) : 0 < W 1.26 X := by
  rcases ((quartic_bounds X).2.trans (quartic_bounds X).1).eq_or_lt with h|h
  · exact zero_case hx h.symm _
  obtain ⟨x,d,_,s,_,sp⟩ := Cone.nine_geometry X
  rw [expansion]
  have hn := nn X
  apply positive h s.toSix (Cone.ninth_floor sp) (L := 8/1.26+2*N X/9) (Or.inl le_rfl) (by positivity)
  apply le_of_eq
  unfold K
  field_simp
  ring

theorem strict_upper : star < 1.26 :=
  (exact_threshold (by norm_num)).mp
    (high_of_positive (by norm_num : (0:ℝ)<6) (by norm_num) upper_positive)

theorem interval :
    0.76453729957994237228 < Ray.critical ∧ Ray.critical ≤ star ∧ star < 1.26 :=
  ⟨Ray.critical_bounds.1,Ray.critical_le_star,strict_upper⟩

theorem two_field {k : ℝ} (hk : 1.26 ≤ k) :
    ExactPair 1 (energy 1 0.08355109347883612 0.14786264428575807 3 6 3 k) :=
  upper_side (strict_upper.trans_le hk)

theorem constant {k : ℝ} (hk : 0.0381 ≤ k) :
    ExactGround 1 (Vhat 1 0.08355109347883612 0.14786264428575807 3 k) := by
  apply fixed_of_positive
  intro X hx
  rcases ((quartic_bounds X).2.trans (quartic_bounds X).1).eq_or_lt with h|h
  · exact fixed_zero hx h.symm k
  obtain ⟨x,d,_,s,_,sp⟩ := Cone.nine_geometry X
  simp only [Vhat,V,one_pow,mul_one,div_one]
  exact positive h s.toSix (Cone.ninth_floor sp) (L := 1/(4*0.0381)) (Or.inr le_rfl)
    (by norm_num) (by linarith only [hk])

end MAAT.Benchmark.Nine
