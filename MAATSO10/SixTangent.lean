import MAATSO10.SixResult
/-! An additional rational certificate. Use a tangent to the residual
estimate before optimizing the square in the cubic invariant. -/
noncomputable section
namespace MAAT.Benchmark.Tangent
open Heavy
set_option maxHeartbeats 2400000

def cap (n p R : ℝ) :=
  (3*0.46125/2+0.582/2 + 3/(2*0.46125)*R)*(n-R) +
  85/(14*0.582)*(p-8*R*(n-R))

lemma tangent {n p c r d : ℝ} (s : Cone.Six n p c r d) :
    |c| ≤ cap n p (r^2) := by
  have hh : |c| ≤ 3*r*d^2+0.582/2*d^2 + 85/(14*0.582)*(p-8*r^2*d^2) := by
    rcases (sq_nonneg d).eq_or_lt with h|h
    · have hd : d = 0 := sq_eq_zero_iff.mp h.symm
      have hf := s.floor
      have hc := s.cube
      rw [hd] at hf hc ⊢
      linarith only [hf,hc]
    apply le_of_mul_le_mul_right _ h
    let y := max 0 (|c|-3*r*d^2)
    have he : |c|-3*r*d^2 ≤ y := le_max_right _ _
    have hl : 7*y^2 ≤ 85*d^2*(p-8*r^2*d^2) := s.residual
    linarith only [hl,sq_nonneg (y-0.582*d^2),mul_le_mul_of_nonneg_right he h.le]
  unfold cap
  rw [show n-r^2=d^2 by linarith only [s.split]]
  linarith only [hh,mul_nonneg (sq_nonneg (r-0.46125)) (sq_nonneg d)]

def Envelope (n L : ℝ) := L ≤ 8/1.62236+2*n/9 ∨ L ≤ 1/(4*0.048587)

lemma completion {K L : ℝ} (hL : 0 < L) (hk : 1 ≤ 4*K*L) (c b : ℝ) :
    b*c+K*c^2 + b^2*L ≥ 0 := by
  apply nonneg_of_mul_nonneg_right _ hL
  linarith only [sq_nonneg (c+2*b*L),mul_le_mul_of_nonneg_right hk (sq_nonneg c)]

lemma small {n p R L : ℝ} (h : Envelope n L) (hn : 0 ≤ n) (hu : n ≤ 1.2)
    (lo : 0.2202*n ≤ R) (hi : R ≤ 0.226*n) (hs : 5*n*(2*n-4*R) ≤ 4*p) :
    0 < 3*(n-1)^2+a*p-0.00429*cap n p R-(b-0.00429)^2*L := by
  have margin := mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)
  have ex := mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hu)
  have mid := mul_nonneg (sub_nonneg.mpr lo) hn
  unfold a b cap
  rcases h with h|h
  · linarith only [h,hs,margin,ex,mid,lo,sq_nonneg (n-0.96485),sq_nonneg (n-0.96486)]
  · linarith only [h,hs,margin,ex,mid,lo,sq_nonneg (n-0.96411),sq_nonneg (n-0.96412)]

lemma radius {n p R L : ℝ} (h : Envelope n L) (hn : 0 ≤ n)
    (hs : 5*n*(2*n-4*R) ≤ 4*p) (hf : 8*R*(n-R) ≤ p)
    (he : 3*(n-1)^2+a*p ≤ b^2*L) :
    (0.2202*n ≤ R ∧ R ≤ 0.226*n) ∨ 0.7225 < R := by
  unfold a b at he
  have low : p < 1.399*n^2 := by
    by_contra! h1
    rcases h with h|h
    · linarith only [he,h1,h,sq_nonneg (n-0.96327),sq_nonneg (n-0.96328)]
    · linarith only [he,h1,h,sq_nonneg (n-0.96249),sq_nonneg (n-0.96250)]
  have l : 0.2202*n ≤ R := by
    by_contra! hl
    linarith only [low,hs,mul_le_mul_of_nonneg_left hl.le hn]
  rcases le_or_gt R (0.226*n) with hi|hi
  · exact Or.inl ⟨l,hi⟩
  right
  have big : 0.774*n ≤ R := by
    by_contra! hu
    linarith only [low,hf,mul_pos (sub_pos.mpr hi) (sub_pos.mpr hu),sq_nonneg n]
  by_contra! hu
  have m := mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ R+0.7225-n by linarith)
  rcases h with h|h <;>
    linarith only [he,h,hf,m,sq_nonneg (n-0.91),sq_nonneg (n-0.93)]

lemma large {n p c r d K : ℝ} (hp : 0 < p) (hr : 0 ≤ r) (hd : 0 ≤ d)
    (hs : n = r^2+d^2) (hP : 8*r^2*d^2 ≤ p) (hC : c ≤ 3*r*d^2+5.59*d^3)
    (h5 : 7*(max 0 (c-3*r*d^2))^2 ≤ 85*d^2*(p-8*r^2*d^2))
    (hR : 0.7225 < r^2) (km : 0.048 ≤ K) :
    0 < 3*(n-1)^2+0.0835*p-0.148*c+K*c^2 := by
  by_contra! E
  have r8 : 0.85 ≤ r := by
    by_contra! h
    linarith only [hR,mul_le_mul_of_nonneg_right h.le hr,h]
  have bd := mul_le_mul_of_nonneg_right km (sq_nonneg c)
  by_cases small : c ≤ 3*r*d^2
  · have hh : 3*r ≤ 0.45*8*r^2 := by
      linarith only [r8,sq_nonneg (r-0.85)]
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
  have uu : u ≤ 5.59*d := by
    apply le_of_mul_le_mul_right _ dd
    linarith only [uc,hC]
  have du : u^2 ≤ 31.25*d^2 := by
    linarith only [mul_le_mul_of_nonneg_left uu hu,mul_le_mul_of_nonneg_right uu hd,dd]
  rw [max_eq_right hpos.le,← uc] at h5
  have pp : (8*r^2+7/85*u^2)*d^2 ≤ p := by
    apply le_of_mul_le_mul_right _ dd
    linarith only [h5]
  have eq : (3*r+u)*d^2=c := by linarith only [uc]
  have sq : ((3*r+u)*d^2)^2=c^2 := by rw [eq]
  rw [hs] at E
  linarith only [E,pp,eq,sq,bd,mul_pos (Sixth.near r d u r8 hu du) dd,
    sq_nonneg (r^2+d^2-1+0.05*d^2)]

theorem positive {n p c r d k L : ℝ} (hn : 0 ≤ n) (hp : 0 < p)
    (s : Cone.Six n p c r d) (h : Envelope n L) (hL : 0 < L) (hk : 1 ≤ 4*k*L) :
    0 < 3*(n-1)^2+a*p+b*c+k*c^2 := by
  by_contra! he
  have hc : 3*(n-1)^2+a*p ≤ b^2*L := by
    linarith only [he,completion hL hk c b]
  have hu : n ≤ 1.2 := by
    by_contra! hh
    unfold a b at hc
    rcases h with h|h <;> linarith only [h,hc,hp,hh,sq_nonneg (n-1.2)]
  have hf : 8*r^2*(n-r^2) ≤ p := by
    rw [show n-r^2=d^2 by linarith only [s.split]]
    exact s.floor
  rcases radius h hn s.shadow hf hc with ⟨lo,hi⟩|hi
  · linarith only [small h hn hu lo hi s.shadow,he,tangent s,neg_le_abs c,
      completion hL hk c (b-0.00429)]
  have km : 0.048 ≤ k := by
    by_contra! ht
    have hm := mul_lt_mul_of_pos_right ht hL
    rcases h with h|h <;> linarith only [hm,hu,h,hk]
  have e := large hp s.hr s.hd s.split s.floor s.cube s.residual hi km
  rw [sq_abs] at e
  unfold a b at he
  linarith only [e,he,hp,neg_le_abs c,abs_nonneg c]

end MAAT.Benchmark.Tangent
