import MAATSO10.HeavyGround
/-! An exact rational certificate. No optimization or rounding is used. -/
noncomputable section
namespace MAAT.Benchmark

def a : ℝ := 0.08355109347883612
def b : ℝ := 0.14786264428575807

lemma force_radius {n p R : ℝ}
    (hn : 0 ≤ n) (h : 3*(n-1)^2 + 0.0835*p ≤ 0.05476)
    (hd : n*(n-R) ≤ p) (hp : 8*R*(n-R) ≤ p) :
    0.83 < R := by
  by_contra! hR
  by_cases lo : R ≤ 1/4
  · linarith only [h,hd,mul_nonneg hn (sub_nonneg.mpr lo),
      sq_nonneg (n - 6.020875/6.167)]
  · linarith only [h,hp,hR,le_of_not_ge lo,mul_nonneg (sub_nonneg.mpr (le_of_not_ge lo)) (sub_nonneg.mpr hR),
      sq_nonneg (n-1+0.668*R/6)]

theorem scalar_positive {n p c r d : ℝ}
    (hn : 0 ≤ n) (hr : 0 ≤ r) (hs : 0 ≤ d)
    (he : n = r^2 + d^2) (pp : 0 < p) (hd : n*(n-r^2) ≤ p)
    (hp : 8*r^2*d^2 ≤ p) (hc : |c| ≤ (3*r+6*d)*d^2) :
    0 < 3*(n-1)^2+a*p+b*c+(1/10)*c^2 := by
  by_contra! h
  have ha : 0.0835 < a := by norm_num [a]
  have hb : |b| ≤ 0.148 := by norm_num [b]
  have hl : -(0.148 * |c|) ≤ b*c := by
    refine le_trans ?_ (neg_abs_le (b*c))
    rw [abs_mul]
    exact neg_le_neg (mul_le_mul_of_nonneg_right hb (abs_nonneg _))
  have hu : 3*(n-1)^2 + 0.0835*p + (1/10)*|c|^2 ≤ 0.148*|c| := by
    rw [sq_abs]
    linarith only [h,hl,mul_lt_mul_of_pos_right ha pp]
  have joint : 3*(n-1)^2 + 0.0835*p ≤ 0.05476 := by
    linarith only [hu,sq_nonneg (|c|-0.74)]
  have hr2 : 0.83 < r^2 := force_radius hn joint hd (by rw [he]; ring_nf at hp ⊢; exact hp)
  have hr1 : 0.91 ≤ r := by nlinarith only [hr,hr2]
  have hp' : 6.64*d^2 ≤ p := by
    linarith only [hp,mul_le_mul_of_nonneg_right hr2.le (sq_nonneg d)]
  have q : |c| ≤ (0.413+0.91*d)*p := by
    have rr : 3*r ≤ 0.413*(8*r^2) := by
      nlinarith only [hr1,mul_nonneg hr (sub_nonneg.mpr hr1)]
    linarith only [hc,mul_le_mul_of_nonneg_right rr (sq_nonneg d),hp,
      mul_le_mul_of_nonneg_left hp' hs,pow_nonneg hs 3]
  have low : 0.56*p ≤ |c| := by
    linarith only [hu,sq_nonneg (n-1),sq_nonneg |c|,pp]
  have sq : (0.56*p)^2 ≤ |c|^2 := pow_le_pow_left₀ (by positivity) low 2
  have cert : 0 < 0.0835-0.148*(0.413+0.91*d)+0.1*0.56^2*6.64*d^2 := by
    linarith only [sq_nonneg (d-0.13468/(2*0.2082304))]
  linarith only [hu,q,sq,sq_nonneg (n-1),mul_pos cert pp,mul_le_mul_of_nonneg_right hp' pp.le]

end MAAT.Benchmark
