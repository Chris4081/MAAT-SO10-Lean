import Ten.Coordinate
import Ten.Relax
noncomputable section
namespace Ten
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect
open scoped ComplexConjugate
set_option maxHeartbeats 6500000

theorem reference_slope : Slope starState 0 := by
  have v := (fixed_energy _ star_data.1.1 star_data.1.2.1).1
  have e : energy starState = 0 := by linarith only [v,star_data.2]
  intro u
  simpa only [response,objective,e,zero_mul,sub_zero] using (grad_zero u).deriv

theorem reference_variance : Var starState = 320/729 := by
  rw [←phStar]
  have z : ((Real.sqrt (1/18))^2) = 1/18 := Real.sq_sqrt (by norm_num)
  have m : ‖(3:ℂ)‖^2 = 9 := by norm_num
  rw [←weighted_h _ (phData _ _ m z).1 (phDiag _ _ m z)]
  simp only [phT _ _ m z,phH _ _ m z]
  simp (config := {decide := true}) [Fin.sum_univ_succ,PairLift.block]
  norm_num

theorem reference_check :
    (∀ k, Eqns starState k ↔ k = 0) ∧ W starState = 31/27 ∧
    price starState = 172/243 ∧ K starState = 320/243 ∧ G starState = 8/81 ∧
    scalarDeficit starState = 0 ∧ allowance starState 0 phIndex = 0 := by
  have n : N starState = 1 := star_data.1.1
  have p := star_data.1.2.1
  have w : W starState = 31/27 := by
    unfold W; linarith only [Attack91.score starState n p,star_data.2]
  have dg : Diag starState := by
    rw [←phStar]
    exact phDiag _ _ (by norm_num) (Real.sq_sqrt (by norm_num))
  have s := reference_slope
  have e := of_slope _ n p dg 0 s
  have v := reference_variance
  have b := budget _ n dg 0 e
  have k := contraction_balance _ n p dg 0 s
  have score := scalar_on_stationary _ n p dg 0 s
  rw [star_data.2] at score
  rw [v,w,mu] at b k
  refine ⟨?_,w,by linarith only [b],by linarith only [k],?_,by linarith only [score],?_⟩
  · intro j
    exact ⟨fun f => unique_axis _ n dg (by linarith only [w]) j 0 f e,fun d => d.symm ▸ e⟩
  · unfold G
    linarith only [b,k]
  · have ph := phBoundary 3 (Real.sqrt (1/18)) (by norm_num) (Real.sq_sqrt (by norm_num))
    rw [phStar] at ph
    obtain ⟨m,d,l,h⟩ := ph
    rw [allowance,netCharge,shortfall,l,h,m,d]
    ring

end Ten
#check Ten.reference_slope
#print axioms Ten.reference_slope
#check Ten.reference_variance
#print axioms Ten.reference_variance
#check Ten.reference_check
#print axioms Ten.reference_check
