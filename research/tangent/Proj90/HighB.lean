import Proj90.High

/-! The previous tolerance of 0.0003 is too large at L = 2.597.
Three further supporting lines remove the excess near small v. -/
noncomputable section
namespace Proj90.Adapt
open Fock16 Purity16 FourCut Proj91
set_option maxHeartbeats 4400000

theorem local0 (q g : ℝ) (h : BFProj.Common q g) : q+0.000146297*g^2 ≤ 1.15477511 := by
  obtain ⟨z,k,β,s,t,i,j,hz,hu,rfl,rfl,n,ip,cap,p,c⟩ := h
  apply Proj91.chord _ _ _ _ _ _ _ _ _ _ _ 0.5772060797 1.7321949731 0.5776385402 hz hu hz hu n ip cap p c <;>
    norm_num [check,top,other,tangent]

theorem add0 (m v L : ℝ) (data : BFProj.Data m v L) :
    m+0.0065*v ≤ 1.73224731-0.2887361*L := by
  apply Joint91.support m v L 1.73224731 0.2887361 0.0065
    (57730291/100000000) (15001514954275631/17322473100000000) (433238190347951077832351/1500151495427563100000000) (63381400681814540975/433238190347951077832351) data <;> try norm_num
  intro q g h
  linarith only [local0 q g h,sq_nonneg g]

theorem local1 (q g : ℝ) (h : BFProj.Common q g) : q+0.0004981321*g^2 ≤ 1.15495122 := by
  obtain ⟨z,k,β,s,t,i,j,hz,hu,rfl,rfl,n,ip,cap,p,c⟩ := h
  apply Proj91.chord _ _ _ _ _ _ _ _ _ _ _ 0.5768534639 1.7325473279 0.5783425994 hz hu hz hu n ip cap p c <;>
    norm_num [check,top,other,tangent]

theorem add1 (m v L : ℝ) (data : BFProj.Data m v L) :
    m+0.012*v ≤ 1.73271684-0.28888281*L := by
  apply Joint91.support m v L 1.73271684 0.28888281 0.012
    (360741/625000) (1250422765499187/1443930700000000) (36147224071443612793361/125042276549918700000000) (18006087823188292800/36147224071443612793361) data <;> try norm_num
  intro q g h
  linarith only [local1 q g h,sq_nonneg g]

theorem local2 (q g : ℝ) (h : BFProj.Common q g) : q+0.0054566061*g^2 ≤ 1.15750214 := by
  obtain ⟨z,k,β,s,t,i,j,hz,hu,rfl,rfl,n,ip,cap,p,c⟩ := h
  apply Proj91.chord _ _ _ _ _ _ _ _ _ _ _ 0.5718649404 1.7375015021 0.588167476 hz hu hz hu n ip cap p c <;>
    norm_num [check,top,other,tangent]

theorem add2 (m v L : ℝ) (data : BFProj.Data m v L) :
    m+0.04*v ≤ 1.73943-0.29096393*L := by
  apply Joint91.support m v L 1.73943 0.29096393 0.04
    (14389357/25000000) (15056825586203/17394300000000) (441500098352290563221/1505682558620300000000) (2409092093792480000/441500098352290563221) data <;> try norm_num
  intro q g h
  linarith only [local2 q g h,sq_nonneg g]


lemma hstrip {m v x D l τ a b : ℝ} (m0 : 0 ≤ m)
    (lo : 2.597 ≤ x) (line : m+τ*v ≤ D-l*x) (va : a ≤ v) (vb : v ≤ b)
    (ab : a < b) (lp : 0 ≤ l)
    (p : (D-l*2.597-τ*a)^2+a^2/2+(4-2.597)^2/8 ≤ 109/90-0.0000001)
    (q : (D-l*2.597-τ*b)^2+b^2/2+(4-2.597)^2/8 ≤ 109/90-0.0000001) :
    m^2+v^2/2+(4-2.597)^2/8 < 109/90 := by
  have pm : m ≤ D-l*2.597-τ*v := by linarith only [line,mul_le_mul_of_nonneg_left lo lp]
  have c : (D-l*2.597-τ*v)^2+v^2/2+(4-2.597)^2/8 ≤ 109/90-0.0000001 := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr ab)
    linarith only [mul_le_mul_of_nonneg_left p (sub_nonneg.mpr vb),
      mul_le_mul_of_nonneg_left q (sub_nonneg.mpr va),
      mul_nonneg (mul_nonneg (sub_nonneg.mpr ab.le) (show 0 ≤ τ^2+1/2 by positivity))
        (mul_nonneg (sub_nonneg.mpr va) (sub_nonneg.mpr vb))]
  linarith only [c,pow_le_pow_left₀ m0 pm 2]

theorem high (x : Space) (hx : grade 4 x) (unit : ‖x‖^2 = 1)
    (lo : 2.597 ≤ occupation x) : CPair.wt (CPair.coeff x) < 109/90 := by
  obtain ⟨hl,_,_,w,q,_,mz⟩ := four x hx unit
  have d := BFProj.coupled x hx unit
  have h6 := pow_le_pow_left₀ (show 0 ≤ 6-occupation x by linarith only [hl])
    (sub_le_sub_left lo 6) 2
  have h4 := pow_le_pow_left₀ (sub_nonneg.mpr hl) (sub_le_sub_left lo 4) 2
  have v0 : 0 ≤ Vout x := Real.sqrt_nonneg _
  have vb : Vout x ≤ 0.72 := by
    apply le_of_sq_le_sq _ (by norm_num)
    linarith only [q,h4,sq_nonneg (Yout x)]
  have m0 : 0 ≤ M x := norm_nonneg _
  suffices M x ^2+Vout x ^2/2+(4-2.597)^2/8 < 109/90 by
    linarith only [this,w,q,h4]
  rcases le_or_gt (Vout x) 0.007 with h0|h0
  · linarith only [mz,h6,pow_le_pow_left₀ v0 h0 2]
  rcases le_or_gt (Vout x) 0.018 with h1|h1
  · apply hstrip m0 lo (add0 _ _ _ d) h0.le h1 <;> norm_num
  rcases le_or_gt (Vout x) 0.032 with h2|h2
  · apply hstrip m0 lo (add1 _ _ _ d) h1.le h2 <;> norm_num
  rcases le_or_gt (Vout x) 0.057 with h3|h3
  · apply hstrip m0 lo (line0 _ _ _ d) h2.le h3 <;> norm_num
  rcases le_or_gt (Vout x) 0.091 with h4|h4
  · apply hstrip m0 lo (add2 _ _ _ d) h3.le h4 <;> norm_num
  rcases le_or_gt (Vout x) 0.128 with h5|h5
  · apply hstrip m0 lo (line1 _ _ _ d) h4.le h5 <;> norm_num
  rcases le_or_gt (Vout x) 0.228 with h6|h6
  · apply hstrip m0 lo (line2 _ _ _ d) h5.le h6 <;> norm_num
  rcases le_or_gt (Vout x) 0.427 with h7|h7
  · apply hstrip m0 lo (line3 _ _ _ d) h6.le h7 <;> norm_num
  apply hstrip m0 lo (line4 _ _ _ d) h7.le vb <;> norm_num
end Proj90.Adapt
#print axioms Proj90.Adapt.local0
#print axioms Proj90.Adapt.local1
#print axioms Proj90.Adapt.local2
#print axioms Proj90.Adapt.add0
#print axioms Proj90.Adapt.add1
#print axioms Proj90.Adapt.add2
#print axioms Proj90.Adapt.hstrip
#print axioms Proj90.Adapt.high
