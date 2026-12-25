import Better.Wide

/- Outside the narrow error regime, use the mass on the leading blade
   to control the phase-optimized overlap. Retain the joint cost of
   the odd masses and the imbalance in the two extreme sectors. -/
noncomputable section
namespace Better
open Orbit89 Purity16 Fock16 DeletionFock16 FourCut
set_option maxHeartbeats 6000000

theorem far (x : Paper16.Input) (n : ∑ i, ‖x i‖^2 = 1) (p : Paper16.P₁ x = 7/54)
    (small : budget x ≤ 0.015) : 2.63 ≤ Attack91.L₄ x := by
  linarith only [control x n p,(Dual89.variance x n p).1,small]

theorem far_charge (y : Space) (hy : grade 4 y) (n : ‖y‖^2 = 1)
    (hi : occupation y ≤ 8/3) (lo : 2.63 ≤ occupation y) {B : ℝ}
    (b : B = 27*(31/27-CPair.wt (CPair.coeff y))+(224/9)*(8/3-occupation y))
    (small : B ≤ 0.015) : massError y + (8/3-occupation y) ≤ (508/39)*B := by
  obtain ⟨hl,_,_,w,q,_⟩ := four y hy n
  have ts := mul_le_mul_of_nonneg_right (sub_le_sub_left lo (8/3)) (sub_nonneg.mpr hi)
  have pay : 27*slack y + 0.68*(8/3-occupation y) ≤ B := by
    unfold slack Dual89.cap
    linarith only [b,ts,hi]
  have sq4 := pow_le_pow_left₀ (sub_nonneg.mpr hl) (sub_le_sub_left lo 4) 2
  have vb : Vout y ≤ 0.706 := by
    apply le_of_sq_le_sq _ (by norm_num)
    linarith only [q,sq_nonneg (Yout y),sq4]
  have j := joint508 (M y) (Vout y) (occupation y) (by linarith only [lo]) hi
    (norm_nonneg _) (Real.sqrt_nonneg _) vb (BFProj.coupled y hy n)
  have gap : (6-occupation y)^2/12 ≤ (M y)^2 + (Vout y)^2/2 + slack y := by
    unfold slack Dual89.cap
    linarith only [q,w]
  have cost : (6-occupation y)^2/12 - (M y)^2 ≤ (127/2)*slack y := by
    linarith only [gap,j]
  have big : 19/6 ≤ Real.sqrt 12*M y := by
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (show 0 ≤ M y from norm_nonneg _))
    rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 12)]
    linarith only [cost,pay,small,hi,
      pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 6-8/3) (sub_le_sub_left hi 6) 2]
  have f := mass_balance y hy n (by linarith only [lo]) (by linarith only [hi,big])
  linarith only [f,cost,pay,hi]

theorem far_strong (y : Space) (hy : grade 4 y) (n : ‖y‖^2 = 1)
    (hi : occupation y ≤ 8/3) (lo : 2.63 ≤ occupation y) {B : ℝ}
    (b : B = 27*(31/27-CPair.wt (CPair.coeff y))+(224/9)*(8/3-occupation y))
    (small : B ≤ 0.015) : 0.2979 ≤ mass first y 0 := by
  have c := far_charge y hy n hi lo b small
  unfold massError at c
  have bal : mass first y 4 = mass first y 0-1/3+
      (8/3-occupation y+mass first y 1-mass first y 3)/2 := by
    linarith only [n,total_mass first y,(four y hy n).2.2.1]
  linarith only [c,bal,small,nonneg y 3,sq_nonneg (mass first y 0 - 3*mass first y 4 - 2/9)]

theorem far_frame (y : Space) (hy : grade 4 y) (n : ‖y‖^2 = 1)
    (hi : occupation y ≤ 8/3) (lo : 2.63 ≤ occupation y) {B : ℝ}
    (b : B = 27*(31/27-CPair.wt (CPair.coeff y))+(224/9)*(8/3-occupation y))
    (small : B ≤ 0.015) : 0.18 ≤ mass first y 0 := by
  linarith only [far_strong y hy n hi lo b small]

end Better
#check Better.far
#print axioms Better.far
#check Better.far_charge
#print axioms Better.far_charge
#check Better.far_strong
#print axioms Better.far_strong
#check Better.far_frame
#print axioms Better.far_frame
