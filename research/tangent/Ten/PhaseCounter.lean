import Ten.PhaseValues
import Ten.PhaseChange

/- The converse to the ten necessary equations fails in genuine complex
   coordinates. Restricting to the diagonal orbital directions loses a
   relative phase. The explicit witness is below the score 89. -/
noncomputable section
namespace Ten
open FieldHessian Orbit89 Paper16 Purity16 Fock16 Connect Finset
open PairLift (blade block edge mate code isolated absent present)
open DeletionFock16 (pair pair_formula pair_neg10 pair_put phase split_total)
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 9300000
set_option maxRecDepth 11500

theorem phNorm (a : ℂ) (ha : ‖a‖^2 = 9) : ‖a+2‖^2 = 13 + 4*a.re := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.re_ofNat,Complex.im_ofNat] at ha ⊢
  linarith only [ha]

theorem phScore (a : ℂ) (b : ℝ) (ha : ‖a‖^2 = 9) (hb : b^2 = 1/18) :
    972*P₂ (phState a b) = 77 + 4*a.re := by
  obtain ⟨n,p⟩ := phData a b ha hb
  have l := Attack91.score _ n p
  have w := phW a b hb
  rw [phNorm _ ha] at w
  unfold W at w
  linarith only [l,w]

theorem phEqns (a : ℂ) (b : ℝ) (ha : ‖a‖^2 = 9) (hb : b^2 = 1/18) :
    Eqns (phState a b) (27/10*(1-a.re/3)) := by
  intro i
  have row := phRow a b hb i
  rw [missing_row,phW a b hb,phMass] at row
  rw [phT a b ha hb,phH a b ha hb,phW a b hb]
  simp only [phNorm _ ha] at row ⊢
  by_cases e : block i < 2 <;> simp only [e,if_true,if_false] at row ⊢ <;> linarith only [row]

theorem phNoSlope (a : ℂ) (b : ℝ) (ha : ‖a‖^2 = 9) (hb : b^2 = 1/18)
    (hi : a.im ≠ 0) : ∀ k, ¬Slope (phState a b) k := by
  intro k s
  obtain ⟨n,p⟩ := phData a b ha hb
  have e := bladeReal _ n p (phDiag a b ha hb) k s phIndex (Complex.I*a*b)
  have f := (bladeWedge (phState a b) phIndex (Complex.I*a*b)).unique (phTangent a b hb)
  rw [e,phTangentZero,mul_zero] at f
  exact hi (by linarith only [f])

theorem phaseCounter : ∃ x : Input, N x = 1 ∧ P₁ x = 7/54 ∧ Diag x ∧
    972*P₂ x = 77 ∧ Eqns x (27/10) ∧ ∀ k, ¬Slope x k := by
  let a := 3 * Complex.I
  let b := Real.sqrt (1/18)
  have ha : ‖a‖^2 = 9 := by norm_num [a]
  have hb : b^2 = 1/18 := Real.sq_sqrt (by norm_num)
  have hr : a.re = 0 := by simp [a]
  have hi : a.im ≠ 0 := by norm_num [a]
  obtain ⟨n,p⟩ := phData a b ha hb
  refine ⟨phState a b,n,p,phDiag _ _ ha hb,?_,?_,phNoSlope _ _ ha hb hi⟩
  · rw [phScore _ _ ha hb,hr]; ring
  · simpa only [hr,zero_div,sub_zero,mul_one] using phEqns _ _ ha hb

/-- Such examples attain every intermediate score below 89 and above
    65, so the ten equations alone do not characterize stationarity
    even arbitrarily close to the candidate score from below. -/
theorem phaseInterval (q : ℝ) (low : 65 < q) (high : q < 89) :
    ∃ x : Input, N x = 1 ∧ P₁ x = 7/54 ∧ Diag x ∧
      972*P₂ x = q ∧ Eqns x (9/40*(89-q)) ∧ ∀ k, ¬Slope x k := by
  let u := (q-77)/4
  have pos : 0 < 9-u^2 := by
    unfold u
    linarith only [mul_pos (sub_pos.mpr low) (sub_pos.mpr high)]
  let a : ℂ := ⟨u,Real.sqrt (9-u^2)⟩
  let b := Real.sqrt (1/18)
  have ha : ‖a‖^2 = 9 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    change u*u + Real.sqrt (9-u^2)*Real.sqrt (9-u^2) = 9
    rw [Real.mul_self_sqrt pos.le]
    ring
  have hb : b^2 = 1/18 := Real.sq_sqrt (by norm_num)
  have hi : a.im ≠ 0 := (Real.sqrt_pos.mpr pos).ne'
  obtain ⟨n,p⟩ := phData a b ha hb
  refine ⟨phState a b,n,p,phDiag _ _ ha hb,?_,?_,phNoSlope _ _ ha hb hi⟩
  · rw [phScore _ _ ha hb,show a.re = (q-77)/4 from rfl]; ring
  · rw [show 9/40*(89-q) = 27/10*(1-a.re/3) by
          rw [show a.re = (q-77)/4 from rfl]; ring]
    exact phEqns _ _ ha hb

end Ten
#check Ten.phNorm
#print axioms Ten.phNorm
#check Ten.phScore
#print axioms Ten.phScore
#check Ten.phEqns
#print axioms Ten.phEqns
#check Ten.phNoSlope
#print axioms Ten.phNoSlope
#check Ten.phaseCounter
#print axioms Ten.phaseCounter
#check Ten.phaseInterval
#print axioms Ten.phaseInterval
