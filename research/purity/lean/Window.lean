import Sixth
noncomputable section
namespace Columns
set_option maxHeartbeats 4600000

-- Divide the scalar pairing with the unit direction of F^2 by its operator norm s.
theorem scaled {L K d j f s : ℝ} (a : VB.Pieces L K d j (f/s))
    (l A : ℝ) (hl : 0 ≤ l) (test : VB.Allows L K l A) : j+l*(f/s) ≤ A*d :=
  VB.support a l A hl test

theorem window (s t w r : ℝ) (pos : 0 < s) (norm : s^2+t^2=1)
    (ord : t^2 ≤ s^2) (mass : (264/3275)*s ≤ 0.14*w)
    (proj : r ≤ t^2*w+s^2*(1-w))
    (dir : 0.4107^2 ≤ 4*(0.14*(5937/4585)+0.8185*0.14*r)*
       (0.254-0.8185/1.8185*(392/3275)^2/0.085))
    (test : ∀ l A : ℝ, 0 ≤ l → VB.Allows 0.8 1.4 l A →
      0.14*(5937/4585)+l*((264/3275)/s) ≤ A*0.14) :
    0.757 < s ∧ s < 0.911 ∧ 0.4838041 < r := by
  have p := test 0.35 1.561 (by norm_num) (by unfold VB.Allows; norm_num)
  have lo : 0.757 < s := by
    have q := mul_le_mul_of_nonneg_right p pos.le
    field_simp at q
    linarith
  have rr : 0.4838041 < r := by linarith only [dir]
  refine ⟨lo,?_,rr⟩
  by_contra! h
  have diff : 0 ≤ 2*s^2-1 := by linarith
  have wt : (528/917)*s ≤ w := by linarith only [mass]
  have bd : r ≤ s^2-(2*s^2-1)*(528/917)*s := by
    linarith only [proj,congrArg (fun z => z*w) norm,mul_le_mul_of_nonneg_left wt diff]
  linarith only [bd,rr,h,sq_nonneg (s-0.911),
    mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (s-0.911))]

#print axioms scaled
#print axioms window
end Columns
