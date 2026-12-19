import MAATSO10.TenTrial

/-! Supplemental, conditional spectral test. The derivation of the block
variance bound in docs/Ten.md is on paper only. It is not a premise of
TenResult or TenWindow. -/
noncomputable section
namespace MAAT.Cone
set_option maxHeartbeats 3200000

def gapTest (R z s0 s1 s2 lo hi : ℝ) : Prop :=
  let m := R+s2/2+s1/4
  4*(hi-m)*(m-lo) ≤ s2^2-z^2+s1*(s2+s1)+2*s1*(s0+3*s2)

/-- Even allowing all choices of the hidden sectors at the first trial,
two scale tests plus the extra variance condition are inconsistent. -/
theorem gap_excludes {s0 s1 s2 b : ℝ} (pos : 0 ≤ s1)
    (mass : s0+s1+s2 = 1-0.555^2) (z : 0.57 ≤ s2)
    (w : 0 ≤ 0.95-4*(1-(-2))*b+4*(1-(-2))^2*0.555^2*s0)
    (d : 4*(0.95-4*(1-0.35)*b+4*(1-0.35)^2*0.555^2*s0) ≤
      3*(1.609442-(1-0.35^2)*0.555^2*(4*(1-0.555^2)+4*s0+2*s1)))
    (gap : gapTest (0.555^2) 0.57 s0 s1 s2 0.33 0.722) : False := by
  have a : 0.091+0.375*s1 ≤ s0 := by linarith only [pos,w,d]
  have h : s2+1.375*s1 ≤ 0.601 := by linarith only [a,mass]
  have k : s1 ≤ 0.023 := by linarith only [h,z]
  have sq : s2^2-0.57^2 ≤ 0.037-1.6*s1 := by
    linarith only [h,pos,mul_nonneg (sub_nonneg.mpr (show s2 ≤ 0.601 by linarith only [h,pos]))
      (sub_nonneg.mpr z)]
  have rem : s1*(s2+s1)+2*s1*(s0+3*s2) ≤ 4.5*s1 := by
    have q : s2+s1+2*(s0+3*s2) ≤ 4.5 := by linarith only [pos,mass,h]
    linarith only [mul_le_mul_of_nonneg_left q pos]
  let m := 0.555^2+s2/2+s1/4
  have low : 0.593 ≤ m := by unfold m; linarith only [z,pos]
  have high : m ≤ 0.615 := by unfold m; linarith only [h,pos]
  have loss : 0.112 < 4*(0.722-m)*(m-0.33) := by
    linarith only [mul_le_mul_of_nonneg_right
      (show 0.107 ≤ 0.722-m by linarith only [high])
      (show 0 ≤ m-0.33 by linarith only [low]),low]
  change 4*(0.722-m)*(m-0.33) ≤ _ at gap
  linarith only [sq,rem,k,gap,loss]

end MAAT.Cone
