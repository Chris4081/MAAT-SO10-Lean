import Purity.Maximum
/-! Remove the grade-one exclusion from the scalar 4+6 argument.
Grade three still has to vanish. The geometry is stated separately in the notes. -/
noncomputable section
namespace MAAT.Fermion
set_option maxHeartbeats 2600000

lemma projected_cross (a c d : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (ht : 2*c ≤ a) (hk : 2*(c+3*d/4) ≤ a+d/4) :
    Real.sqrt (a*c/3)+d/3 ≤ Real.sqrt ((a+d/4)*(c+3*d/4)/3) := by
  let r := Real.sqrt (a*c/3)
  let R := Real.sqrt ((a+d/4)*(c+3*d/4)/3)
  have f (x y : ℝ) (hy : 0 ≤ y) (hx : 2*y ≤ x) :
      8*Real.sqrt (x*y/3) ≤ 3*x+y := by
    have xp : 0 ≤ x := by linarith
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    nlinarith only [sq_nonneg (x-2*y),sq_nonneg y,
      mul_nonneg (sub_nonneg.mpr hx) hy]
  have z : 8*r ≤ 3*a+c := f a c hc ht
  have k := hk
  · have Z : 8*R ≤ 3*(a+d/4)+(c+3*d/4) := f _ _ (by positivity) k
    have rs : r^2=a*c/3 := Real.sq_sqrt (by positivity)
    have Rs : R^2=(a+d/4)*(c+3*d/4)/3 := Real.sq_sqrt (by positivity)
    change r+d/3 ≤ R
    by_contra! h
    have pos : 0 < R+r := by
      have rp : 0 ≤ r := Real.sqrt_nonneg _
      rcases hd.eq_or_lt with h0|h0
      · rw [← h0] at Rs h
        have Rp : 0 ≤ R := Real.sqrt_nonneg _
        nlinarith only [Rp,rp,h,Rs,rs]
      · have : 0 < R := by unfold R; positivity
        positivity
    linarith only [mul_pos (sub_pos.mpr h) pos,rs,Rs,
      mul_le_mul_of_nonneg_right z hd,mul_le_mul_of_nonneg_right Z hd]

theorem odd_extension (a b c d W : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (n : a+b+c+d=1) (occupation : 4*a+2*b+d=8/3)
    (w : W ≤ 4*a*c + 8*b*Real.sqrt (a*c/3)+4/3*b^2 + 6*b*d +
      4*b*c + 4*d*Real.sqrt (b*c) + d^2) :
    W+d/9 ≤ 31/27 ∧ (W=31/27 → d=0 ∧ b=1/3) := by
  let A := a+d/4
  let C := c+3*d/4
  have hn : A+b+C=1 := by unfold A C; linarith
  have ht : 4*A+2*b=8/3 := by unfold A; linarith
  have pa : 0 ≤ A := by unfold A; positivity
  have pc : 0 ≤ C := by unfold C; positivity
  let L := Real.sqrt (A*C/3)
  have hl : L^2=A*C/3 := Real.sq_sqrt (by positivity)
  have hcross : 3*(2*b*L)^2 ≤ 4*A*C*b^2 := by rw [mul_pow,hl]; exact le_of_eq (by ring)
  have z : Real.sqrt (a*c/3)+d/3 ≤ L :=
    projected_cross a c d ha hc hd (by linarith) (by linarith)
  have aux : 4*Real.sqrt (b*c) ≤ b+4*c := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    nlinarith only [sq_nonneg (b-4*c)]
  have w' : W+d/9 ≤ 4*A*C+4*(2*b*L)+4/3*b^2+4*b*C := by
    have hbd : 1/9 ≤ 3*a-3*c-4/3*b-d/4 := by linarith
    unfold A C
    linarith only [w,mul_le_mul_of_nonneg_left z hb,mul_le_mul_of_nonneg_left aux hd,
      mul_le_mul_of_nonneg_left hbd hd]
  obtain ⟨le,eq⟩ := Purity89.cut A b C (W+d/9) (2*b*L) pa hb pc hn ht hcross w'
  exact ⟨le,fun h => ⟨by linarith,eq (by linarith)⟩⟩

end MAAT.Fermion
