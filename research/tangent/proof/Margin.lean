import Upper
import ProjectionTest
import Ten.WeightedGap

noncomputable section
namespace RestMargin
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 4800000

/-- A common affine choice of local coefficients, tangent at occupation 3/8.
    After clearing the positive denominator the slack for r = u*(W-w) is
    (20/9) * (8/3 - a) * (u - 3/8)^2 * (W - w). -/
theorem row_tangent (u w W r : ℝ) (lo : 0 ≤ u) (hi : u ≤ 1) (hw : w ≤ W)
    (hr : r ≤ u * (W-w)) :
    16*r / (1/6 + 20/9*u) + (43/18 - (1/6 + 20/9*u)) * (w*u) ≤
      19/9 * (u*(W-w)) + 75/16 * (W-w) + 20/9 * ((u-u^2)*W) := by
  rw [← le_sub_iff_add_le,div_le_iff₀ (by positivity)]
  have a : 0 ≤ 8/3 - (1/6 + 20/9*u) := by linarith only [hi]
  linarith only [hr,mul_nonneg (mul_nonneg a (sq_nonneg (u-3/8))) (sub_nonneg.mpr hw)]

theorem weighted (x : Input) (n : N x = 1) (p : P₁ x = 7/54) (dg : Diag x)
    (d : ℝ) (hd : ∀ i, d ≤ 20/9*(1 - t x i)) :
    (92/9-2*d)*Ten.K x ≤ (19/9+d)*Ten.price x + (75/8+20/9*(52/27)-4*d)*W x := by
  have hi (i : Orb) : t x i ≤ 1 := by
    have e := CPair.putnorm (load x) i
    rw [load_norm,show ∑ j, ‖x j‖^2 = 1 from n] at e
    exact sub_nonneg.mp (e ▸ sq_nonneg _)
  have lo (i : Orb) : 0 ≤ t x i := sq_nonneg _
  have gap := weightedGap x p dg (fun i => 1/6 + 20/9*t x i) (43/18-d)
    (fun i => ⟨by linarith only [lo i],by linarith only [hd i]⟩)
  have h := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    row_tangent (t x i) (w x i) (W x) (rowCap x i) (lo i) (hi i) (weight_le x i) (min_le_right _ _)
  have tr : ∑ i, (W x - w x i) = 2*W x := by
    simp_rw [← missing_row]
    exact missing_total x
  have total : ∑ i, (w x i * t x i) = 4*W x - Ten.price x := by
    unfold Ten.price
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib,← Finset.sum_mul,massTrace x n,sub_sub_cancel]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have m := gap
  conv_rhs at m =>
    arg 2
    ext i
    rw [show 16*rowCap x i / (1/6+20/9*t x i) +
        (43/18 - d - (1/6+20/9*t x i))*(w x i*t x i) =
        16*rowCap x i / (1/6+20/9*t x i) +
        (43/18 - (1/6+20/9*t x i))*(w x i*t x i) - d*(w x i*t x i) from by ring]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,total] at m
  have v := le_trans m (sub_le_sub h (le_refl _))

  have a : ∑ i, (1/6+20/9*t x i) = (95/9 : ℝ) := by
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
      show Fintype.card Orb = 10 from rfl,nsmul_eq_mul,← Finset.mul_sum,massTrace x n]
    norm_num
  unfold Diag at dg
  rw [a,Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    ← Finset.mul_sum,tr,← Finset.sum_mul,Finset.sum_sub_distrib,massTrace x n,dg] at v
  unfold Ten.K Ten.price
  unfold Ten.price at v
  change _ * ‖CPair.kill (CPair.polar (load x)) (load x)‖^2 ≤ _ at v
  linarith only [v]

theorem kill_price (x : Input) (n : N x = 1) (p : P₁ x = 7/54) (dg : Diag x) :
    92/9*Ten.K x ≤ 19/9*Ten.price x + (75/8+20/9*(52/27))*W x := by
  have hi (i : Orb) : 0 ≤ 20/9*(1 - t x i) := by
    have e := CPair.putnorm (load x) i
    rw [load_norm,show ∑ j, ‖x j‖^2 = 1 from n] at e
    exact mul_nonneg (by norm_num) (e ▸ sq_nonneg _)
  linarith only [weighted x n p dg 0 hi]

theorem polar (x : Input) (n : N x = 1) (p : P₁ x = 7/54) (dg : Diag x) :
    ‖gradient6 x‖^2 ≤ (1 + 5309/7128)*W x := by
  have c : ‖gradient6 x‖^2 = W x - price x + Ten.K x := carIdentity x n p dg
  have g : 0 ≤ 2*price x - Ten.K x := gap_nonneg x p dg
  linarith only [c,g,kill_price x n p dg]

theorem adaptive (x : Input) (n : N x = 1) (p : P₁ x = 7/54) (dg : Diag x)
    (hw : 27/64 ≤ W x) :
    ‖gradient6 x‖^2 + 137/315*G x ≤ (1 + 3607/4860)*W x := by
  have hi (i : Orb) : 1/6 ≤ 20/9*(1 - t x i) := by
    by_contra! h
    have a : 37/40 < t x i := by linarith only [h]
    linarith only [floor_ceiling x n i,hw,a,sq_nonneg (t x i - 37/40)]
  have c : ‖gradient6 x‖^2 = W x - Ten.price x + Ten.K x := carIdentity x n p dg
  unfold Ten.G
  linarith only [c,weighted x n p dg (1/6) hi]

theorem trial (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (t : ℝ) (hi : t ≤ 1) :
    248/729 - (1-t)*(4/27+5309/7128)*W x - t^2*Var x + t*G x + (t-optimal x)^2*Var x ≤
    SevenAudit.margin x := by
  have h := identity_all x n p dg
  rw [residual_formula x n dg] at h
  have a := fitted_all x n dg t
  rw [residual_formula x n dg] at a
  unfold SevenAudit.margin
  linarith only [a,congrArg (fun r : ℝ => t*r) h,
    mul_le_mul_of_nonneg_left (polar x n p dg) (sub_nonneg.mpr hi)]

theorem coarse (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (w : W x ≤ 0.437) : 0 < SevenAudit.margin x := by
  have b := trial x n p dg 0.2564 (by norm_num)
  linarith only [b,w,var_cap_exact x n dg,gap_nonneg x p dg,
    mul_nonneg (sq_nonneg (0.2564-optimal x)) (var_nonneg x)]

theorem positive (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (w : W x ≤ 0.43829) : 0 < SevenAudit.margin x := by
  rcases le_total (W x) (27/64) with lo|hi
  · exact coarse x n p dg (by linarith only [lo])
  have b := identity_all x n p dg
  rw [residual_formula x n dg] at b
  have a := fitted_all x n dg 0.2564
  rw [residual_formula x n dg] at a
  unfold SevenAudit.margin
  linarith only [b,a,adaptive x n p dg hi,w,var_cap_exact x n dg,gap_nonneg x p dg,
    mul_nonneg (sq_nonneg (0.2564-optimal x)) (var_nonneg x)]

theorem tensor (ψ : State) (alt : Alternating ψ) (n : normalized ψ)
    (p : p₁ ψ = 7/54) (low : 972*p₂ ψ ≤ 69.83383) :
    ∃ U : Matrix10, Unitary16.Unitary U ∧ Diag (Cut16.move U (compress ψ)) ∧
    ∀ V : Matrix10, Unitary16.Unitary V →
      let y := Cut16.move V (compress ψ)
      Diag y → residualSq y (optimal y) < (W y+8/27)*(31/27-W y) := by
  have nx : N (compress ψ) = 1 := by
    rw [N,← load_norm,← tensor_norm _ (load_grade _),tensor_compress ψ alt];exact n
  have px : P₁ (compress ψ) = 7/54 := by rw [P₁,tensor_compress ψ alt,p]
  obtain ⟨U,hu,_,_,_,_,_,sq,_,_,_⟩ := Attack91.frame _ nx
  refine ⟨U,hu,sq.trans (by rw [px];norm_num),?_⟩
  intro V hv y dg
  have ny : N y = 1 := (Cut16.norm_preserved V hv _).trans nx
  have py : P₁ y = 7/54 := (Cut16.unchanged V hv _).1.trans px
  have z : P₂ y = p₂ ψ := by
    rw [show P₂ y = P₂ (compress ψ) from (Cut16.unchanged V hv _).2,
      P₂,tensor_compress ψ alt]
  have e : 972*P₂ y = 58+27*W y := Attack91.score y ny py
  rw [z] at e
  exact sub_pos.mp (positive y ny py dg (by linarith only [low,e]))

/-- The high branch applies to every putative maximizer because the
    five-pair witness attains 89. No stationarity is needed for this step. -/
theorem high (x : Input) (n : N x = 1) (p : P₁ x = 7/54) (dg : Diag x)
    (hw : 31/27 ≤ W x) :
    ‖gradient6 x‖^2 + 264/635*G x ≤ (1 + 22417/30480)*W x := by
  have hi (i : Orb) : 43/81 ≤ 20/9*(1 - t x i) := by
    linarith only [(uniform_floor x n hw i).2]
  have c : ‖gradient6 x‖^2 = W x - Ten.price x + Ten.K x := carIdentity x n p dg
  unfold Ten.G
  linarith only [c,weighted x n p dg (43/81) hi]

theorem multiplier_floor (x : Input) (n : N x = 1) (p : P₁ x = 7/54) (dg : Diag x)
    (k : ℝ) (s : Slope x k) (q : 89 ≤ 972*P₂ x) : -718497/242393 ≤ k := by
  have hw : 31/27 ≤ W x := by unfold W; linarith only [q, Attack91.score x n p]
  have wp : 0 < W x := by linarith only [hw]
  have h := high x n p dg hw
  have e : ‖gradient6 x‖^2 = W x ^ 2 + ((9-k)/9)^2 * Var x := elNorm x n p dg k s
  have gb := gap_balance x n p dg k s
  have g := gap_nonneg x p dg
  have low : 8/27 * W x ≤ (1-(k/9)^2)*Var x := by
    linarith only [gb,g,mul_le_mul_of_nonneg_right hw wp.le]
  have vp : 0 < Var x := by
    linarith only [low,wp,mul_nonneg (sq_nonneg (k/9)) (var_nonneg x)]
  by_contra! bad
  have a : 0 < 9-k := by linarith only [bad]
  linarith only [e,h,g,low,mul_le_mul_of_nonneg_right hw wp.le,
    mul_pos (mul_pos (sub_pos.mpr bad) a) vp]

theorem maximum_floor (x : Input) (n : N x = 1) (p : P₁ x = 7/54) (dg : Diag x)
    (mx : Ten.Maximal x) : -718497/242393 ≤ orbitalK x := by
  apply multiplier_floor x n p dg _ (known_slope x n p dg mx)
  linarith only [mx starState star_data.1.1 star_data.1.2.1,star_data.2]

end RestMargin
#check RestMargin.row_tangent
#print axioms RestMargin.row_tangent
#check RestMargin.kill_price
#print axioms RestMargin.kill_price
#check RestMargin.polar
#print axioms RestMargin.polar
#check RestMargin.trial
#print axioms RestMargin.trial
#check RestMargin.positive
#print axioms RestMargin.positive
#check RestMargin.tensor
#print axioms RestMargin.tensor
#check RestMargin.weighted
#print axioms RestMargin.weighted
#check RestMargin.adaptive
#print axioms RestMargin.adaptive
#check RestMargin.coarse
#print axioms RestMargin.coarse
#check RestMargin.high
#print axioms RestMargin.high
#check RestMargin.multiplier_floor
#print axioms RestMargin.multiplier_floor
#check RestMargin.maximum_floor
#print axioms RestMargin.maximum_floor
