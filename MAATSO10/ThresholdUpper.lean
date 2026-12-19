import MAATSO10.CayleyLine
/-! An upper bracket from the three cone inequalities. Its endpoint is sharp
for those scalar constraints considered in isolation. -/
noncomputable section
namespace MAAT.Benchmark.Relax
open Heavy
set_option maxHeartbeats 1300000

def center : ℝ := (6+2*b^2/9)/(6+7*a/4)
def top : ℝ := 8*b^2/(3-(3+7*a/8)*center^2)

theorem top_bounds : 2.625316266159518 < top ∧ top < 2.625316266159519 := by
  constructor <;> norm_num [top,center,a,b]

def loss (n : ℝ) := b^2*(8/top+2*n/9)
lemma identity (n : ℝ) :
    3*(n-1)^2+a*(7/8*n^2)-loss n = (3+7*a/8)*(n-center)^2 := by
  unfold loss top center a b
  ring

lemma top_pos : 0 < top := lt_trans (by norm_num) top_bounds.1
lemma square_bound (n c : ℝ) (hn : 0 ≤ n) : 0 ≤ b*c + K top n*c^2 + loss n := by
  have ht := top_pos
  have hp : 0 < K top n := by unfold K; positivity
  have he : 4*K top n*loss n = b^2 := by
    have hu : 0 < (6:ℝ)^2+top*n := by positivity
    unfold K loss
    field_simp
    ring
  apply nonneg_of_mul_nonneg_right _ (show 0 < 4*K top n by positivity)
  linarith only [sq_nonneg (b+2*K top n*c),he]

lemma radius {n p R : ℝ} (hn : 0 ≤ n) (hd : n*(n-R) ≤ p)
    (hp : 8*R*(n-R) ≤ p) (h : 3*(n-1)^2 + a*p < loss n) : 0.82 < R := by
  have ha : 0 < a := by norm_num [a]
  have low : p < 7/8*n^2 := by
    apply lt_of_mul_lt_mul_left _ ha.le
    linarith only [h,identity n,mul_nonneg (show 0 ≤ 3+7*a/8 by positivity) (sq_nonneg (n-center))]
  have hl : n/8 < R := by
    by_contra! hR
    linarith only [low,hd,mul_nonneg hn (sub_nonneg.mpr hR)]
  have hu : 7*n/8 < R := by
    by_contra! hR
    linarith only [low,hp,mul_nonneg (sub_nonneg.mpr hl.le) (sub_nonneg.mpr hR)]
  by_contra! hR
  have h2 : 8*0.82*(n-0.82) ≤ p := by
    linarith only [hp,mul_nonneg (sub_nonneg.mpr hR) (show 0 ≤ R+0.82-n by linarith)]
  have h3 := mul_le_mul_of_nonneg_left h2 ha.le
  unfold loss top center a b at h
  unfold a at h3
  linarith only [h,h3,sq_nonneg (n-0.909),sq_nonneg (n-0.910)]

lemma small {d u : ℝ} (hu : 0 ≤ u) (h : u ≤ 0.415+0.915*d) :
    0 < 0.0835-0.148*u+0.073*6.56*(u*d)^2 := by
  have h1 := mul_le_mul_of_nonneg_left h hu
  linarith only [h1,sq_nonneg (u*d-0.162),sq_nonneg (u-0.64),sq_nonneg (u-0.65)]

theorem positive {n p c r d : ℝ}
    (hn : 0 ≤ n) (hr : 0 ≤ r) (hs : 0 ≤ d)
    (he : n = r^2 + d^2) (pp : 0 < p) (hd : n*(n-r^2) ≤ p)
    (hp : 8*r^2*d^2 ≤ p) (hc : |c| ≤ (3*r+6*d)*d^2) :
    0 ≤ 3*(n-1)^2+a*p+b*c+K top n*c^2 := by
  by_contra! h
  have ha : 0.0835 < a := by norm_num [a]
  have joint : 3*(n-1)^2 + a*p < loss n := by linarith only [h,square_bound n c hn]
  have ht := top_pos
  have hn' : n < 1.3 := by
    by_contra! hi
    have hpos := mul_pos (show 0 < a by norm_num [a]) pp
    unfold loss top center a b at joint
    unfold a at hpos
    linarith only [joint,hi,hpos,sq_nonneg (n-1.3)]
  have hk : 0.073 ≤ K top n := by
    apply (le_div_iff₀ (by positivity : 0 < 8*((6:ℝ)^2+top*n))).mpr
    linarith only [top_bounds.1,mul_lt_mul_of_pos_left hn' ht]
  have hr2 := radius (R:=r^2) hn hd (by rw [he]; ring_nf at hp ⊢; exact hp) joint
  have hr1 : 0.905 ≤ r := by nlinarith only [hr,hr2]
  have hp' : 6.56*d^2 ≤ p := by
    linarith only [hp,mul_le_mul_of_nonneg_right hr2.le (sq_nonneg d)]
  have q : |c| ≤ (0.415+0.915*d)*p := by
    have rr : 3*r ≤ 0.415*(8*r^2) := by
      nlinarith only [hr1,mul_nonneg hr (sub_nonneg.mpr hr1)]
    linarith only [hc,mul_le_mul_of_nonneg_right rr (sq_nonneg d),hp,
      mul_le_mul_of_nonneg_left hp' hs,pow_nonneg hs 3]
  let u := |c|/p
  have hu : 0 ≤ u := by unfold u; positivity
  have e : u*p = |c| := div_mul_cancel₀ _ pp.ne'
  have cert := small hu ((div_le_iff₀ pp).mpr q)
  have heq : u^2*p^2 = c^2 := by rw [← mul_pow,e,sq_abs]
  have hb : |b| ≤ 0.148 := by norm_num [b]
  have hl : -(0.148 * |c|) ≤ b*c := by
    refine le_trans ?_ (neg_abs_le (b*c))
    rw [abs_mul]
    exact neg_le_neg (mul_le_mul_of_nonneg_right hb (abs_nonneg _))
  linarith only [h,hl,mul_pos cert pp,sq_nonneg (n-1),e,heq,
    mul_le_mul_of_nonneg_right hp' (show 0 ≤ u^2*p by positivity),
    mul_le_mul_of_nonneg_right hk (sq_nonneg c),mul_lt_mul_of_pos_right ha pp]

theorem upper : star ≤ top := by
  apply (reduced_threshold top_pos.le).mp
  intro x
  rw [expansion]
  obtain ⟨r,d,hr,hd,he,hp,hq,hc⟩ := Cone.cone_estimates x
  rcases ((quartic_bounds x).2.trans (quartic_bounds x).1).eq_or_lt with h|h
  · rw [← h,(zero_P h.symm).2]
    simp
    positivity
  exact positive (nn x) hr hd he h hp hq hc

theorem bracket : Ray.lo < star ∧ star ≤ top := ⟨Ray.global_interval.1,upper⟩

def sampleC := -2*b*(8/top+2*center/9)

theorem scalar_obstruction :
    ∃ (n p c r d : ℝ), 0 ≤ n ∧ 0 ≤ r ∧ 0 ≤ d ∧ n = r^2+d^2 ∧ 0 < p ∧
      n*(n-r^2) ≤ p ∧ 8*r^2*d^2 ≤ p ∧ |c| ≤ (3*r+6*d)*d^2 ∧
      3*(n-1)^2+a*p+b*c+K top n*c^2 = 0 ∧
      ∀ k, 0 ≤ k → k < top → 3*(n-1)^2+a*p+b*c+K k n*c^2 < 0 := by
  let r := Real.sqrt (center/8)
  let d := Real.sqrt (7*center/8)
  have hn : 0.97 < center := by norm_num [center,a,b]
  have hn0 : 0 ≤ center := by linarith
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hr2 : r^2 = center/8 := Real.sq_sqrt (by positivity)
  have hd2 : d^2 = 7*center/8 := Real.sq_sqrt (by positivity)
  have cs : -1 < sampleC ∧ sampleC < 0 := by
    constructor <;> norm_num [sampleC,top,center,a,b]
  have hz : 3*(center-1)^2+a*(7/8*center^2)+b*sampleC+K top center*sampleC^2 = 0 := by
    norm_num [K,sampleC,top,center,a,b]
  refine ⟨center,7/8*center^2,sampleC,r,d,hn0,hr,hd,?_,?_,?_,?_,?_,hz,?_⟩
  · rw [hr2,hd2]; ring
  · have : 0 < center := by linarith
    positivity
  · rw [hr2]; exact le_of_eq (by ring)
  · rw [hr2,hd2]; exact le_of_eq (by ring)
  · have hs : 0.9 ≤ d := by nlinarith
    rw [abs_of_neg cs.2,hd2]
    linarith only [cs.1,mul_le_mul (show 5 ≤ 3*r+6*d by linarith)
      (show 0.8 ≤ 7*center/8 by linarith) (by norm_num) (show 0 ≤ 3*r+6*d by positivity)]
  intro k hk hk'
  have ht := top_pos
  have hm : K k center < K top center := by
    unfold K
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    linarith only [hk']
  linarith only [hz,mul_lt_mul_of_pos_right hm (sq_pos_of_ne_zero cs.2.ne)]

end MAAT.Benchmark.Relax
