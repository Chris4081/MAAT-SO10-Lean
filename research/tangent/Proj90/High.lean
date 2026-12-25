import Proj91.Close
import BFProj.Coupled

/-! Extend the high-occupation branch to the physical endpoint 8/3.
The five lines and horizontal interpolation are unchanged.
Only the new vertical endpoint and the projection transfer are checked here. -/
noncomputable section
namespace Proj90
open BFProj FourCut Purity16 Fock16 Proj91
set_option maxHeartbeats 4400000

lemma vertical {D l τ L v : ℝ}
    (low : 2.56 ≤ L) (high : L ≤ (8/3)) (c : 1/12 ≤ l^2)
    (a : excess D l τ 2.56 v ≤ 0.0003)
    (b : excess D l τ (8/3) v ≤ 0.0003) :
    excess D l τ L v ≤ 0.0003 := by
  unfold excess at *
  linarith only [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr high),
    mul_le_mul_of_nonneg_left b (sub_nonneg.mpr low),
    mul_nonneg (sub_nonneg.mpr c) (mul_nonneg (sub_nonneg.mpr low) (sub_nonneg.mpr high))]

lemma strip {D l τ L v m x a b : ℝ}
    (m0 : 0 ≤ m) (low : 2.56 ≤ L) (high : L ≤ (8/3)) (lo : L ≤ x)
    (line : m+τ*v ≤ D-l*x) (va : a ≤ v) (vb : v ≤ b)
    (ab : a < b) (lp : 0 ≤ l) (c : 1/12 ≤ l^2)
    (p : excess D l τ 2.56 a ≤ 0.0003)
    (q : excess D l τ (8/3) a ≤ 0.0003)
    (r : excess D l τ 2.56 b ≤ 0.0003)
    (s : excess D l τ (8/3) b ≤ 0.0003) :
    m^2+v^2/2 ≤ (6-L)^2/12 + 0.0003 := by
  have pm : m ≤ D-l*L-τ*v := by linarith only [line,mul_le_mul_of_nonneg_left lo lp]
  have h := horizontal ab va vb (Proj90.vertical low high c p q) (Proj90.vertical low high c r s)
  unfold excess at h
  linarith only [h, pow_le_pow_left₀ m0 pm 2]

theorem projected (m v x L : ℝ) (low : 2.56 ≤ L) (high : L ≤ (8/3))
    (lo : L ≤ x) (m0 : 0 ≤ m) (v0 : 0 ≤ v) (vb : v ≤ 0.72)
    (d : Data m v x) (mcap : 12*m^2 ≤ (6-L)^2) :
    m^2+v^2/2 ≤ (6-L)^2/12 + 0.0003 := by
  rcases le_or_gt v 0.024 with h0|h0
  · linarith only [mcap,pow_le_pow_left₀ v0 h0 2]
  rcases le_or_gt v 0.071 with h1|h1
  · apply Proj90.strip m0 low high lo (line0 m v x d) h0.le h1 <;> norm_num [excess]
  rcases le_or_gt v 0.128 with h2|h2
  · apply Proj90.strip m0 low high lo (line1 m v x d) h1.le h2 <;> norm_num [excess]
  rcases le_or_gt v 0.228 with h3|h3
  · apply Proj90.strip m0 low high lo (line2 m v x d) h2.le h3 <;> norm_num [excess]
  rcases le_or_gt v 0.427 with h4|h4
  · apply Proj90.strip m0 low high lo (line3 m v x d) h3.le h4 <;> norm_num [excess]
  apply Proj90.strip m0 low high lo (line4 m v x d) h4.le vb <;> norm_num [excess]

theorem close (x : Space) (hx : grade 4 x) (unit : ‖x‖^2 = 1)
    (L : ℝ) (low : 2.56 ≤ L) (high : L ≤ (8/3)) (lo : L ≤ occupation x)
    :
    CPair.wt (CPair.coeff x) ≤ (6-L)^2/12 + (4-L)^2/8 + 0.0003 := by
  have d := BFProj.coupled x hx unit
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
  have c := Proj90.projected _ _ _ _ low high lo m0 v0 vb d (mz.trans h6)
  linarith only [c,w,q,h4]


theorem high90 (x : Space) (hx : grade 4 x) (unit : ‖x‖^2 = 1)
    (lo : 2.626 ≤ occupation x) : CPair.wt (CPair.coeff x) < 32/27 := by
  linarith only [Proj90.close x hx unit 2.626 (by norm_num) (by norm_num) lo]

end Proj90
#print axioms Proj90.vertical
#print axioms Proj90.strip
#print axioms Proj90.projected
#print axioms Proj90.close
#print axioms Proj90.high90
