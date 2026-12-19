import MAATSO10.TransferGeometry
/-! Exact optimization of the improved scalar constraints at the actual
benchmark coefficients. The abstract optimizer need not be a four-form. -/
noncomputable section
namespace MAAT.Benchmark.Strong
open Heavy
set_option maxHeartbeats 1300000

def center : ℝ := (6+2*b^2/9)/(6+2*(135/128)*a)
def top : ℝ := 8*b^2/(3-(3+135/128*a)*center^2)

theorem top_bounds : 2.162442185333483 < top ∧ top < 2.162442185333484 := by
  constructor <;> norm_num [top,center,a,b]

def loss (n : ℝ) := b^2*(8/top+2*n/9)
lemma identity (n : ℝ) :
    3*(n-1)^2+a*(135/128*n^2)-loss n = (3+135/128*a)*(n-center)^2 := by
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

lemma radius {n p R : ℝ}
    (hp : 8*R*(n-R) ≤ p) (h : 3*(n-1)^2 + a*p ≤ loss n) (hl : 5*n/32 < R) :
    0.795 < R ∧ (0.82 < R ∨ n < 0.975) := by
  have ha : 0 < a := by norm_num [a]
  have low : p ≤ 135/128*n^2 := by
    apply le_of_mul_le_mul_left _ ha
    linarith only [h,identity n,mul_nonneg (show 0 ≤ 3+135/128*a by positivity) (sq_nonneg (n-center))]
  have hu : 27*n/32 ≤ R := by
    by_contra! hR
    linarith only [low,hp,mul_pos (sub_pos.mpr hl) (sub_pos.mpr hR)]
  have atR (s : ℝ) (hR : R ≤ s) : 3*(n-1)^2+a*(8*s*(n-s)) ≤ loss n := by
    have h2 : 8*s*(n-s) ≤ p := by
      linarith only [hp,mul_nonneg (sub_nonneg.mpr hR) (show 0 ≤ R+s-n by linarith)]
    linarith only [h,mul_le_mul_of_nonneg_left h2 ha.le]
  constructor
  · by_contra! hR
    have ht := atR _ hR
    unfold loss top center a b at ht
    linarith only [ht,sq_nonneg (n-0.912),sq_nonneg (n-0.913)]
  by_contra! hR
  have ht := atR _ hR.1
  unfold loss top center a b at ht
  linarith only [ht,hR.2,sq_nonneg (n-0.975)]

lemma cap {p c r d m A B : ℝ} (hr : 0 ≤ r) (hd : 0 ≤ d)
    (hp : 8*r^2*d^2 ≤ p) (hc : |c| ≤ 3*r*d^2+5.59*d^3)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (h1 : 3 ≤ A*8*r) (h2 : 5.59 ≤ B*m) (hm : m ≤ 8*r^2) :
    m*d^2 ≤ p ∧ |c| ≤ (A+B*d)*p := by
  have h3 := (mul_le_mul_of_nonneg_right hm (sq_nonneg d)).trans hp
  refine ⟨h3,?_⟩
  linarith only [hc,mul_le_mul_of_nonneg_right h1 (show 0 ≤ r*d^2 by positivity),
    mul_le_mul_of_nonneg_right h2 (pow_nonneg hd 3),mul_le_mul_of_nonneg_left hp ha,
    mul_le_mul_of_nonneg_left h3 (show 0 ≤ B*d by positivity)]

lemma cost {n p c u d m L : ℝ} (pp : 0 < p) (hm : m*d^2 ≤ p)
    (hk : 0.0628 ≤ K top n) (he : u*p = |c|)
    (h : L ≤ 0.0835-0.148*u+0.0628*m*(u*d)^2) :
    L*p ≤ a*p+b*c+K top n*c^2 := by
  have ha : 0.0835 < a := by norm_num [a]
  have heq : u^2*p^2 = c^2 := by rw [← mul_pow,he,sq_abs]
  have hb : |b| ≤ 0.148 := by norm_num [b]
  have hl : -(0.148 * |c|) ≤ b*c := by
    refine le_trans ?_ (neg_abs_le (b*c))
    rw [abs_mul]
    exact neg_le_neg (mul_le_mul_of_nonneg_right hb (abs_nonneg _))
  linarith only [hl,mul_le_mul_of_nonneg_right h pp.le,he,heq,
    mul_le_mul_of_nonneg_right hm (show 0 ≤ u^2*p by positivity),
    mul_le_mul_of_nonneg_right hk (sq_nonneg c),mul_lt_mul_of_pos_right ha pp]

theorem large_overlap {n p c r d : ℝ}
    (hn : 0 ≤ n) (hr : 0 ≤ r) (hs : 0 ≤ d)
    (he : n = r^2 + d^2) (pp : 0 < p) (hl : 5*n/32 < r^2)
    (hp : 8*r^2*d^2 ≤ p) (hc : |c| ≤ 3*r*d^2+5.59*d^3) :
    0 < 3*(n-1)^2+a*p+b*c+K top n*c^2 := by
  by_contra! h
  have joint : 3*(n-1)^2 + a*p ≤ loss n := by linarith only [h,square_bound n c hn]
  have ht := top_pos
  have hn' : n < 1.23 := by
    by_contra! hi
    have hj := joint
    unfold loss top center a b at hj
    linarith only [hj,hi,pp,sq_nonneg (n-1.23)]
  have hk : 0.0628 ≤ K top n := by
    apply (le_div_iff₀ (by positivity : 0 < 8*((6:ℝ)^2+top*n))).mpr
    linarith only [top_bounds.1,mul_lt_mul_of_pos_left hn' ht]
  have hh : n-r^2 = d^2 := by linarith
  obtain ⟨hr2,alt⟩ := radius (R:=r^2) (by rw [hh]; exact hp) joint hl
  let u := |c|/p
  have hu : 0 ≤ u := by unfold u; positivity
  have e : u*p = |c| := div_mul_cancel₀ _ pp.ne'
  rcases alt with high|low
  · have hr1 : 0.904 ≤ r := by nlinarith only [hr,high]
    obtain ⟨hm,hc'⟩ := cap (m:=6.56) (A:=0.415) (B:=0.853) hr hs hp hc
      (by norm_num) (by norm_num) (by linarith) (by norm_num) (by linarith)
    have h1 := mul_le_mul_of_nonneg_left ((div_le_iff₀ pp).mpr hc') hu
    have h2 : 0.0001 ≤ 0.0835-0.148*u+0.0628*6.56*(u*d)^2 := by
      linarith only [h1,sq_nonneg (u*d-0.175),sq_nonneg (u-0.64),sq_nonneg (u-0.65)]
    linarith only [h,pp,cost pp hm hk e h2,sq_nonneg (n-1)]
  have hr1 : 0.891 ≤ r := by nlinarith only [hr,hr2]
  obtain ⟨hm,hc'⟩ := cap (m:=6.36) (A:=0.421) (B:=0.88) hr hs hp hc
    (by norm_num) (by norm_num) (by linarith) (by norm_num) (by linarith)
  have h1 := mul_le_mul_of_nonneg_left ((div_le_iff₀ pp).mpr hc') hu
  have h2 : -0.0015 ≤ 0.0835-0.148*u+0.0628*6.36*(u*d)^2 := by
    linarith only [h1,sq_nonneg (u*d-0.181),sq_nonneg (u-0.66),sq_nonneg (u-0.67)]
  have small : p ≤ 1.1 := by
    unfold loss top center a b at joint
    linarith only [joint,low,sq_nonneg (n-1)]
  linarith only [h,cost pp hm hk e h2,small,low,sq_nonneg (n-0.975)]

lemma small_overlap {n p R : ℝ} (hn : 0 ≤ n) (hd : 5*n*(n-R) ≤ 4*p)
    (h : R ≤ 5*n/32) : 135/128*n^2 ≤ p := by
  linarith only [hd,mul_nonneg hn (sub_nonneg.mpr h)]

theorem nonneg {n p c r d : ℝ}
    (hn : 0 ≤ n) (hr : 0 ≤ r) (hs : 0 ≤ d)
    (he : n = r^2 + d^2) (pp : 0 < p) (hd : 5*n*d^2 ≤ 4*p)
    (hp : 8*r^2*d^2 ≤ p) (hc : |c| ≤ 3*r*d^2+5.59*d^3) :
    0 ≤ 3*(n-1)^2+a*p+b*c+K top n*c^2 := by
  rcases le_or_gt (r^2) (5*n/32) with h|h
  · have hf := small_overlap hn (by rw [show n-r^2=d^2 by linarith]; exact hd) h
    have ha : 0 < a := by norm_num [a]
    linarith only [mul_le_mul_of_nonneg_left hf ha.le,identity n,square_bound n c hn,
      mul_nonneg (show 0 ≤ 3+135/128*a by positivity) (sq_nonneg (n-center))]
  exact (large_overlap hn hr hs he pp h hp hc).le

end MAAT.Benchmark.Strong
