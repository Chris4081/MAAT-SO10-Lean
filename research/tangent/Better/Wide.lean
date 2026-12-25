import Better.WideAux

/- Quantitative mass control throughout B ≤ 1/100. No diagonal
   assumption or second-moment equation is needed in this frame lemma. -/
noncomputable section
namespace Better
open Orbit89 Purity16 Fock16 DeletionFock16 FourCut
set_option maxHeartbeats 6000000

theorem wide_pre (y : Space) (hy : grade 4 y) (n : ‖y‖^2 = 1)
    (hi : occupation y ≤ 8/3) (lo : 2.653 ≤ occupation y) {B : ℝ}
    (b : B = 27*(31/27-CPair.wt (CPair.coeff y))+(224/9)*(8/3-occupation y))
    (small : B ≤ 0.010) :
    27*slack y + 0.81*(8/3-occupation y) ≤ B ∧
    8/3-occupation y ≤ 0.01235 ∧ Vout y ≤ 0.08 ∧
    0.077*Vout y^2 ≤ slack y+0.0062*(8/3-occupation y) ∧
    13/72*massError y ≤ slack y + Vout y^2/2 ∧
    massError y + (8/3-occupation y) ≤ 1.54*B := by
  obtain ⟨hl,_,_,w,q,_⟩ := four y hy n
  have ts := mul_le_mul_of_nonneg_right (sub_le_sub_left lo (8/3)) (sub_nonneg.mpr hi)
  have pay : 27*slack y + 0.81*(8/3-occupation y) ≤ B := by
    unfold slack Dual89.cap
    linarith only [b,ts,hi]
  have gap : slack y ≤ 0.000371 := by linarith only [pay,small,hi]
  have sq4 := pow_le_pow_left₀ (sub_nonneg.mpr hl) (sub_le_sub_left lo 4) 2
  have vb : Vout y ≤ 0.706 := by
    apply le_of_sq_le_sq _ (by norm_num)
    linarith only [q,sq_nonneg (Yout y),sq4]
  have data := BFProj.coupled y hy n
  have delta : (6-occupation y)^2/12 ≤ (M y)^2 + (Vout y)^2/2 + slack y := by
    unfold slack Dual89.cap
    linarith only [q,w]
  have v := wide_projection data (norm_nonneg _) (Real.sqrt_nonneg _) vb hi lo
    (by linarith only [delta,gap])
  have t := wide_curve data (norm_nonneg _) (Real.sqrt_nonneg _) v hi lo
  have odd : 0.077*Vout y^2 ≤ slack y+0.0062*(8/3-occupation y) := by
    linarith only [t,delta]
  have big : 19/6 ≤ Real.sqrt 12*M y := by
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (show 0 ≤ M y from norm_nonneg _))
    rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 12)]
    linarith only [delta,gap,pow_le_pow_left₀ (show 0 ≤ Vout y from Real.sqrt_nonneg _) v 2,
      pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 6-8/3) (sub_le_sub_left hi 6) 2]
  have f := mass_balance y hy n (by linarith only [lo]) (by linarith only [hi,big])
  have g : 13/72*massError y ≤ slack y + Vout y^2/2 := by linarith only [delta,f]
  have sp : 0 ≤ slack y := by
    unfold slack
    linarith only [Dual89.geometric y hy n (by linarith only [lo]) hi,sq_nonneg (Vout y)]
  exact ⟨pay,by linarith only [pay,small,sp],v,odd,g,
    by linarith only [g,odd,pay,hi,sp]⟩

theorem wide_charge (y : Space) (hy : grade 4 y) (n : ‖y‖^2 = 1)
    (hi : occupation y ≤ 8/3) (lo : 2.653 ≤ occupation y) {B : ℝ}
    (b : B = 27*(31/27-CPair.wt (CPair.coeff y))+(224/9)*(8/3-occupation y))
    (small : B ≤ 0.010) :
    6*(mass first y 0-1/2)^2 +
      0.488*((8/3-occupation y) + mass first y 1 + mass first y 3) ≤ 1.54*B := by
  obtain ⟨_,_,_,_,_,cost⟩ := wide_pre y hy n hi lo b small
  let h := mass first y 0 - 1/2
  let r := mass first y 0 - 3*mass first y 4
  let t := 8/3-occupation y
  let A := t+mass first y 1+mass first y 3
  let T := t+mass first y 1-mass first y 3
  have id : 2*h = -r-1.5*T := by
    unfold h r T t
    linarith only [n,total_mass first y,(four y hy n).2.2.1]
  have pay : 1.5*r^2 + A ≤ 1.54*B := by
    unfold massError at cost
    unfold r A t
    linarith only [cost]
  have t0 : 0 ≤ t := sub_nonneg.mpr hi
  have t1 := nonneg y 1
  have t3 := nonneg y 3
  have ap : 0 ≤ A := add_nonneg (add_nonneg t0 t1) t3
  have rr : r^2 ≤ 0.102^2 := by linarith only [pay,ap,small]
  have rh : r ≤ 0.102 := le_of_sq_le_sq rr (by norm_num)
  have rl : -r ≤ 0.102 := le_of_sq_le_sq (by rw [neg_sq];exact rr) (by norm_num)
  have cap : A ≤ 0.0154 := by linarith only [pay,small,sq_nonneg r]
  have rt : r*T ≤ 0.102*A := by
    unfold A T
    linarith only [mul_le_mul_of_nonneg_right rh (add_nonneg t0 t1),mul_le_mul_of_nonneg_right rl t3]
  have tt : T^2 ≤ 0.0154*A := by
    have sq := mul_le_mul_of_nonneg_right cap ap
    unfold A T at *
    linarith only [sq,mul_nonneg (add_nonneg t0 t1) t3]
  have id2 : (2*h)^2 = (-r-1.5*T)^2 := congrArg (fun z : ℝ => z^2) id
  change 6*h^2+0.488*A ≤ 1.54*B
  linarith only [rt,tt,id2,ap,pay]

theorem wide_sharp (y : Space) (hy : grade 4 y) (n : ‖y‖^2 = 1)
    (hi : occupation y ≤ 8/3) (lo : 2.653 ≤ occupation y) {B : ℝ}
    (b : B = 27*(31/27-CPair.wt (CPair.coeff y))+(224/9)*(8/3-occupation y))
    (small : B ≤ 0.010) :
    0.4493 ≤ mass first y 0 ∧ 0.5104 ≤ ‖shrink y‖^2 ∧
    Vout y ≤ 0.0694 ∧ massError y ≤ 0.0154 := by
  have bound := wide_charge y hy n hi lo b small
  obtain ⟨pay,_,_,odd,_,cost⟩ := wide_pre y hy n hi lo b small
  have sq : (mass first y 0 - 1/2)^2 ≤ 0.0507^2 := by
    linarith only [bound,small,nonneg y 1,nonneg y 3,hi]
  have low : -(mass first y 0 - 1/2) ≤ 0.0507 :=
    le_of_sq_le_sq (by rw [neg_sq];exact sq) (by norm_num)
  have up := le_of_sq_le_sq sq (by norm_num)
  rw [shrink_norm,n]
  refine ⟨by linarith only [low],by linarith only [up],?_,by linarith only [cost,hi,small]⟩
  apply le_of_sq_le_sq _ (by norm_num)
  linarith only [pay,small,hi,odd]

theorem wide_frame (y : Space) (hy : grade 4 y) (n : ‖y‖^2 = 1)
    (hi : occupation y ≤ 8/3) (lo : 2.653 ≤ occupation y) {B : ℝ}
    (b : B = 27*(31/27-CPair.wt (CPair.coeff y))+(224/9)*(8/3-occupation y))
    (small : B ≤ 0.010) :
    0.4 ≤ mass first y 0 ∧ 0.49 ≤ ‖shrink y‖^2 ∧ Vout y ≤ 0.08 ∧ massError y ≤ 0.018 := by
  obtain ⟨a,u,v,d⟩ := wide_sharp y hy n hi lo b small
  exact ⟨by linarith only [a],by linarith only [u],by linarith only [v],by linarith only [d]⟩

end Better
#check Better.wide_pre
#print axioms Better.wide_pre
#check Better.wide_charge
#print axioms Better.wide_charge
#check Better.wide_sharp
#print axioms Better.wide_sharp
#check Better.wide_frame
#print axioms Better.wide_frame
