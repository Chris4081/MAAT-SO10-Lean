import Proj91.Lines

/-! A simultaneous bound for the top-four phase.
The cap on W varies with any certified lower bound L for the occupation.
At fixed L each v-strip requires only its two endpoints. The excess over
the reference quadratic is also convex as a function of L. -/
noncomputable section
namespace Proj91
open BFProj FourCut Purity16 Fock16
set_option maxHeartbeats 4400000

def excess (D l τ L v : ℝ) :=
  (D-l*L-τ*v)^2 + v^2/2 - (6-L)^2/12

lemma vertical {D l τ L v : ℝ}
    (low : 2.56 ≤ L) (high : L ≤ 2.587) (c : 1/12 ≤ l^2)
    (a : excess D l τ 2.56 v ≤ 0.0003)
    (b : excess D l τ 2.587 v ≤ 0.0003) :
    excess D l τ L v ≤ 0.0003 := by
  unfold excess at *
  linarith only [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr high),
    mul_le_mul_of_nonneg_left b (sub_nonneg.mpr low),
    mul_nonneg (sub_nonneg.mpr c) (mul_nonneg (sub_nonneg.mpr low) (sub_nonneg.mpr high))]

lemma horizontal {D l τ L v a b : ℝ}
    (ab : a < b) (va : a ≤ v) (vb : v ≤ b)
    (p : excess D l τ L a ≤ 0.0003)
    (q : excess D l τ L b ≤ 0.0003) :
    excess D l τ L v ≤ 0.0003 := by
  unfold excess at *
  apply le_of_mul_le_mul_left _ (sub_pos.mpr ab)
  linarith only [mul_le_mul_of_nonneg_left p (sub_nonneg.mpr vb),
    mul_le_mul_of_nonneg_left q (sub_nonneg.mpr va),
    mul_nonneg (mul_nonneg (sub_nonneg.mpr ab.le) (show 0 ≤ τ^2+1/2 by positivity))
      (mul_nonneg (sub_nonneg.mpr va) (sub_nonneg.mpr vb))]

lemma strip {D l τ L v m x a b : ℝ}
    (m0 : 0 ≤ m) (low : 2.56 ≤ L) (high : L ≤ 2.587) (lo : L ≤ x)
    (line : m+τ*v ≤ D-l*x) (va : a ≤ v) (vb : v ≤ b)
    (ab : a < b) (lp : 0 ≤ l) (c : 1/12 ≤ l^2)
    (p : excess D l τ 2.56 a ≤ 0.0003)
    (q : excess D l τ 2.587 a ≤ 0.0003)
    (r : excess D l τ 2.56 b ≤ 0.0003)
    (s : excess D l τ 2.587 b ≤ 0.0003) :
    m^2+v^2/2 ≤ (6-L)^2/12 + 0.0003 := by
  have pm : m ≤ D-l*L-τ*v := by linarith only [line,mul_le_mul_of_nonneg_left lo lp]
  have h := horizontal ab va vb (vertical low high c p q) (vertical low high c r s)
  unfold excess at h
  linarith only [h, pow_le_pow_left₀ m0 pm 2]

theorem projected (m v x L : ℝ) (low : 2.56 ≤ L) (high : L ≤ 2.587)
    (lo : L ≤ x) (m0 : 0 ≤ m) (v0 : 0 ≤ v) (vb : v ≤ 0.72)
    (d : Data m v x) (mcap : 12*m^2 ≤ (6-L)^2) :
    m^2+v^2/2 ≤ (6-L)^2/12 + 0.0003 := by
  rcases le_or_gt v 0.024 with h0|h0
  · linarith only [mcap,pow_le_pow_left₀ v0 h0 2]
  rcases le_or_gt v 0.071 with h1|h1
  · apply strip m0 low high lo (line0 m v x d) h0.le h1 <;> norm_num [excess]
  rcases le_or_gt v 0.128 with h2|h2
  · apply strip m0 low high lo (line1 m v x d) h1.le h2 <;> norm_num [excess]
  rcases le_or_gt v 0.228 with h3|h3
  · apply strip m0 low high lo (line2 m v x d) h2.le h3 <;> norm_num [excess]
  rcases le_or_gt v 0.427 with h4|h4
  · apply strip m0 low high lo (line3 m v x d) h3.le h4 <;> norm_num [excess]
  apply strip m0 low high lo (line4 m v x d) h4.le vb <;> norm_num [excess]

theorem close (x : Space) (hx : grade 4 x) (unit : ‖x‖^2 = 1)
    (L : ℝ) (low : 2.56 ≤ L) (high : L ≤ 2.587) (lo : L ≤ occupation x)
    (d : Data (M x) (Vout x) (occupation x)) :
    CPair.wt (CPair.coeff x) ≤ (6-L)^2/12 + (4-L)^2/8 + 0.0003 := by
  obtain ⟨hl,_,_,w,q,_,mz⟩ := four x hx unit
  have h6 := pow_le_pow_left₀ (show 0 ≤ 6-occupation x by linarith only [hl])
    (sub_le_sub_left lo 6) 2
  have h4 := pow_le_pow_left₀ (sub_nonneg.mpr hl) (sub_le_sub_left lo 4) 2
  have h4' := pow_le_pow_left₀ (show 0 ≤ 4-L by linarith only [high])
    (sub_le_sub_left low 4) 2
  have v0 : 0 ≤ Vout x := Real.sqrt_nonneg _
  have vb : Vout x ≤ 0.72 := by
    apply le_of_sq_le_sq _ (by norm_num)
    linarith only [q,h4,h4',sq_nonneg (Yout x)]
  have m0 : 0 ≤ M x := norm_nonneg _
  have c := projected _ _ _ _ low high lo m0 v0 vb d (mz.trans h6)
  linarith only [c,w,q,h4]

end Proj91
#print axioms Proj91.strip
#print axioms Proj91.projected
#print axioms Proj91.close
