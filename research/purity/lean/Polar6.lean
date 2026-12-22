import Envelope
-- Draft. The construction of Pieces for the polar test is analytic.
noncomputable section
namespace Polar6
set_option maxHeartbeats 4500000

theorem projection (s t w r : ℝ)
    (pieces : VB.Pieces 0.8 1.4 1 (5937/4585) ((528/917)*(s+t)))
    (hs : 0 ≤ s) (ht : 0 ≤ t) (ord : t^2 ≤ s^2)
    (unit : s^2+t^2=1) (mass : (528/917)*s ≤ w)
    (proj : r ≤ t^2*w+s^2*(1-w)) :
    0.9133 < s ∧ r < 0.482714 := by
  have p := VB.support pieces 0.35 1.561 (by norm_num)
    (by unfold VB.Allows; norm_num)
  have cap : s+t ≤ 244037/184800 := by linarith only [p]
  have low : 0.7 ≤ s := by nlinarith
  have large : 0.9133 < s := by
    by_contra! h
    have le : t^2 ≤ (244037/184800-s)^2 := by
      exact pow_le_pow_left₀ ht (by linarith) 2
    linarith only [le, unit, h, mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr low)]
  have diff : 0 ≤ 2*s^2-1 := by linarith
  have bd : r ≤ s^2-(2*s^2-1)*(528/917)*s := by
    have eq : (s^2+t^2)*w=1*w := congrArg (fun z : ℝ => z*w) unit
    linarith only [proj,eq,mul_le_mul_of_nonneg_left mass diff]
  refine ⟨large, ?_⟩
  linarith only [bd,large,sq_nonneg (s-0.9133),
    mul_nonneg (sub_nonneg.mpr large.le) (sq_nonneg (s-0.9133))]

theorem finish (r Z X Y x w v : ℝ) (hr : r < 0.482714)
    (dir : Z^2 ≤ 4*(0.14*(5937/4585)+0.8185*0.14*r)*
       (0.254-0.8185/1.8185*(392/3275)^2/0.085))
    (hx : x ≤ 0.041) (hw : x+w ≤ 0.1696)
    (hX : X^2 ≤ 4*0.079*x) (hY : Y^2 ≤ 4*0.006*w)
    (hv : v ≤ X+Y+Z) : Z < 0.410592 ∧ v < 0.579973 := by
  have hz : Z < 0.410592 := by
    by_contra! h
    linarith only [dir,hr,h,sq_nonneg (Z-0.410592)]
  have h1 : X ≤ 1.388*x+0.079/1.388 := by
    linarith only [hX,sq_nonneg (X-2*0.079/1.388)]
  have h2 : Y ≤ 0.216*w+0.006/0.216 := by
    linarith only [hY,sq_nonneg (Y-2*0.006/0.216)]
  exact ⟨hz,by linarith only [hv,hz,h1,h2,hx,hw]⟩

#print axioms projection
#print axioms finish
end Polar6
