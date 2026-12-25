import Ten.PhaseChart

noncomputable section
namespace Ten
open FieldHessian Orbit89 Paper16 Purity16 Fock16 Connect Finset
open PairLift (blade block edge mate code isolated absent present)
open DeletionFock16 (pair pair_formula pair_neg10 pair_put phase split_total)
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 9300000
set_option maxRecDepth 11500

theorem phT (a : ℂ) (b : ℝ) (ha : ‖a‖^2 = 9) (hb : b^2 = 1/18) (i : Orb) :
    t (phState a b) i = if block i < 2 then 2/3 else 2/9 := by
  rw [phTrace a b ha]
  generalize block i = m
  fin_cases m <;> simp (config := {decide := true}) [PairBox.degree,EndpointAudit.vec,mul_pow,hb] <;> norm_num

theorem phDiag (a : ℂ) (b : ℝ) (ha : ‖a‖^2 = 9) (hb : b^2 = 1/18) :
    Diag (phState a b) := by
  unfold Diag
  simp only [phT a b ha hb]
  simp (config := {decide := true}) [Fin.sum_univ_succ,block]
  norm_num

theorem phCost (a : ℂ) (b : ℝ) (ha : ‖a‖^2 = 9) (hb : b^2 = 1/18) (i : Fin 10) :
    ‖phSpace a b (blade i)‖^2 * (occSum (phState a b) (blade i) - 56/27) =
      (![8/27,-4/243,-4/243,-4/243,-4/243,-4/243,-4/243,-16/243,-16/243,-16/243] :
        Fin 10 → ℝ) i := by
  rw [phSquares a b ha,PairLift.at_blade]
  change ‖((EndpointAudit.vec 3 b i : ℝ) : ℂ)‖^2 *
    ((∑ k ∈ blade i, t (phState a b) k) - 56/27) = _
  simp only [phT a b ha hb,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  fin_cases i <;> simp (config := {decide := true}) [EndpointAudit.vec,mul_pow,hb,blade,block,Finset.sum_insert] <;> norm_num

theorem phH (a : ℂ) (b : ℝ) (ha : ‖a‖^2 = 9) (hb : b^2 = 1/18) (i : Orb) :
    h (phState a b) i = if block i < 2 then 20/81 else -40/243 := by
  let f : Fin 5 → Finset (Fin 10) := ![{0,1,2,3},{0,4,5,6},{1,4,7,8},{2,5,7,9},{3,6,8,9}]
  have slots : ∀ l : Orb, (univ.filter fun k => l ∈ blade k) = f (block l) := by
    unfold f
    decide +kernel
  rw [h,phLoaded,phSum a b _ (by intro A hA; simp [hA]),← sum_filter,slots]
  simp only [phCost a b ha hb]
  generalize block i = m
  fin_cases m <;> simp (config := {decide := true}) [f,Finset.sum_insert] <;> norm_num

end Ten
#check Ten.phT
#print axioms Ten.phT
#check Ten.phDiag
#print axioms Ten.phDiag
#check Ten.phCost
#print axioms Ten.phCost
#check Ten.phH
#print axioms Ten.phH
