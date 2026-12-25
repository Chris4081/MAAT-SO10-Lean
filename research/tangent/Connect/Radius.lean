import Better.Result

/- Exact scalar part of the projected two-square certificate.
   t = r / r*, r*²=1/8, k=γ / r*. Each row assumes three matrix
   inequalities and a majorant obtained from the two shifted squares. -/
noncomputable section
namespace Connect
set_option maxHeartbeats 4500000

structure RadiusRow where
  lo : ℝ
  hi : ℝ
  θ : ℝ
  p : ℝ
  l : ℝ
  μ : ℝ
  a : ℝ
  b : ℝ
  f : ℝ
  g : ℝ

def radiusQ (d : RadiusRow) := (9-d.θ)^2 / (243/d.p + d.θ - 9/4)
def radiusCost (d : RadiusRow) :=
  8/5 + d.θ*(64/135) + (2916/5)/d.p + (31/27)*d.p*d.l^2 + (64/135)*radiusQ d*d.μ^2
def radiusShift (d : RadiusRow) := (2*d.l*d.p-4*d.μ*radiusQ d)/8
def radiusEnd (a b c lo hi : ℝ) :=
  ∀ x ∈ ({lo, hi} : Set ℝ), ∀ k ∈ ({1.8739, 1.874} : Set ℝ),
    a+b*x^2+k*c*x < -1/10

def radiusValid (d : RadiusRow) :=
  d.lo < d.hi ∧ 0 ≤ d.b ∧ 0 ≤ d.g ∧ 0 ≤ d.θ*d.lo ∧ 0 ≤ d.θ*d.hi ∧
  0 < d.p ∧ 0 < radiusQ d ∧
  -(3/4)*(9+324/d.p)+9-d.θ+(9-d.θ)^2/radiusQ d=0 ∧
  radiusEnd d.a d.b (-4*d.θ) d.lo d.hi ∧
  radiusEnd (d.f+radiusCost d/8) d.g (radiusShift d-4*d.θ) d.lo d.hi

def radiusData (d : RadiusRow) (t k η Z : ℝ) :=
  ∃ H L : ℝ, 0 ≤ L+radiusCost d ∧ H ≤ d.a+d.b*η^2 ∧ H+L/8 ≤ d.f+d.g*η^2 ∧
    Z ≤ H+t^2*((L+radiusCost d)/8)+k*η*(t*radiusShift d-4*d.θ/t)

theorem radius_quad {a b c lo hi x : ℝ}
    (b0 : 0 ≤ b) (lh : lo < hi) (l : lo ≤ x) (h : x ≤ hi)
    (left : a+b*lo^2+c*lo < -1/10) (right : a+b*hi^2+c*hi < -1/10) :
    a+b*x^2+c*x < -1/10 := by
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr lh.le)
  have pay := mul_nonneg (mul_nonneg (sub_nonneg.mpr lh.le) b0)
    (mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr h))
  rcases l.eq_or_lt with e|e
  · subst x
    exact mul_lt_mul_of_pos_left left (sub_pos.mpr lh)
  linarith only [pay,mul_lt_mul_of_pos_left right (sub_pos.mpr e),
    mul_le_mul_of_nonneg_left left.le (sub_nonneg.mpr h)]

theorem radiusEnds {a b c lo hi x k : ℝ}
    (b0 : 0 ≤ b) (lh : lo < hi) (l : lo ≤ x) (h : x ≤ hi)
    (kl : 1.8739 ≤ k) (ku : k ≤ 1.874) (ends : radiusEnd a b c lo hi) :
    a+b*x^2+k*c*x < -1/10 := by
  have endpoint (y : ℝ) (hy : y ∈ ({lo,hi} : Set ℝ)) :
      a+b*y^2+k*c*y < -1/10 := by
    have v := ends y hy 1.8739 (by simp)
    have w := ends y hy 1.874 (by simp)
    rcases le_total 0 (c*y) with p|p
    · linarith only [w,mul_nonneg (sub_nonneg.mpr ku) p]
    · linarith only [v,mul_nonneg (sub_nonneg.mpr kl) (neg_nonneg.mpr p)]
  exact radius_quad b0 lh l h (endpoint lo (by simp)) (endpoint hi (by simp))

theorem radius_row {d : RadiusRow} {t k η Z : ℝ}
    (valid : radiusValid d) (t0 : 0 < t) (t1 : t ≤ 1)
    (kl : 1.8739 ≤ k) (ku : k ≤ 1.874)
    (l : d.lo ≤ η) (h : η ≤ d.hi) (data : radiusData d t k η Z) :
    Z < -1/10 := by
  obtain ⟨H,L,cost,sl,sr,bound⟩ := data
  obtain ⟨lh,b0,g0,ll,hh,_,_,_,left,right⟩ := valid
  have product : 0 ≤ d.θ*η := by
    rcases le_total 0 d.θ with p|p
    · linarith only [ll,mul_nonneg p (sub_nonneg.mpr l)]
    · linarith only [hh,mul_nonneg (neg_nonneg.mpr p) (sub_nonneg.mpr h)]
  have low := radiusEnds b0 lh l h kl ku left
  have high := radiusEnds g0 lh l h kl ku right
  have k0 : 0 ≤ k := by linarith only [kl]
  have sub : k*η*(t*radiusShift d - 4*d.θ/t) ≤ k*η*(t*radiusShift d - 4*d.θ) := by
    apply le_of_mul_le_mul_left _ t0
    have eq : t*(4*d.θ/t) = 4*d.θ := mul_div_cancel₀ _ t0.ne'
    linarith only [mul_nonneg (mul_nonneg k0 product) (sub_nonneg.mpr t1),
      congrArg (fun q => k*η*q) eq]
  have lo : H+k*η*(-4*d.θ) < -1/10 := by linarith only [low,sl]
  have up : H+(L+radiusCost d)/8+k*η*(radiusShift d-4*d.θ) < -1/10 := by
    linarith only [high,sr]
  linarith only [bound,sub,mul_nonneg (mul_nonneg t0.le (sub_nonneg.mpr t1)) cost,
    mul_lt_mul_of_pos_left up t0,mul_le_mul_of_nonneg_left lo.le (sub_nonneg.mpr t1)]

end Connect
#check Connect.radius_quad
#print axioms Connect.radius_quad
#check Connect.radiusEnds
#print axioms Connect.radiusEnds
#check Connect.radius_row
#print axioms Connect.radius_row
