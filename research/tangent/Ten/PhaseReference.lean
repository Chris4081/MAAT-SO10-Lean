import Ten.PhaseCounter
import Ten.Dominant

/- The mass and charge tests are both tight at the reference. They are
   insensitive to the first phase. Even combined with the ten equations
   they cannot replace unrestricted complex stationarity. -/
noncomputable section
namespace Ten
open FieldHessian Orbit89 Paper16 Purity16 Fock16 Connect Finset
open PairLift (blade block edge mate code isolated absent present)
open DeletionFock16 (pair pair_formula pair_neg10 pair_put phase split_total)
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 9300000
set_option maxRecDepth 11500

theorem phIndexBlade : (numbering phIndex).val = blade 0 := by simp [phIndex]

theorem phDisjoint (a : ℂ) (b : ℝ) (hb : b^2 = 1/18) :
    disjointMass (phState a b) phIndex = 1/6 := by
  have support : (univ.filter fun k => Disjoint (blade k) (blade 0)) = {7,8,9} :=
    by decide +kernel
  rw [disjointMass,phIndexBlade,phLoaded,phSum a b _ (by intro A hA; simp [hA]),
    ←sum_filter,support]
  simp (config := {decide := true}) [phAt,phVec,hb,Finset.sum_insert]
  norm_num

theorem phBoundary (a : ℂ) (b : ℝ) (ha : ‖a‖^2 = 9) (hb : b^2 = 1/18) :
    ‖phState a b phIndex‖^2 = 1/2 ∧
    disjointMass (phState a b) phIndex = 1/6 ∧
    occSum (phState a b) (numbering phIndex).val = 8/3 ∧
    loadH (phState a b) (numbering phIndex).val = 80/81 := by
  refine ⟨?_,phDisjoint a b hb,?_,?_⟩
  · rw [phFirst,norm_mul,mul_pow,ha,Complex.norm_real,Real.norm_eq_abs,sq_abs,hb]
    norm_num
  · rw [phIndexBlade]
    change (∑ i ∈ blade 0, t (phState a b) i) = _
    simp only [phT a b ha hb]
    simp (config := {decide := true}) [block,blade,Finset.sum_insert]
    norm_num
  · rw [phIndexBlade,loadH]
    simp only [phH a b ha hb]
    simp (config := {decide := true}) [block,blade,Finset.sum_insert]
    norm_num

theorem phProtected (a : ℂ) (b : ℝ) (ha : ‖a‖^2 = 9) (hb : b^2 = 1/18) :
    Protected (phState a b) phIndex := by
  obtain ⟨v,d,e,g⟩ := phBoundary a b ha hb
  rw [Protected,chargeTest,v,d,e,g]
  norm_num

theorem phStar : phState 3 (Real.sqrt (1/18)) = starState := by
  let b := Real.sqrt (1/18)
  have he : phSpace 3 b = PairLift.state (EndpointAudit.vec 3 b) := by
    ext A : 1
    by_cases u : ∀ i, blade i ≠ A
    · simp [phOutside 3 b _ u,PairLift.outside _ _ u]
    push Not at u
    obtain ⟨i,rfl⟩ := u
    rw [phAt,PairLift.at_blade]
    fin_cases i <;> simp [phVec,EndpointAudit.vec]
  exact congrArg Purity16.read he

theorem protected_star : Protected starState phIndex := by
  rw [←phStar]
  exact phProtected _ _ (by norm_num) (Real.sq_sqrt (by norm_num))

theorem protected_reference : ∃ x : Input, N x=1 ∧ P₁ x=7/54 ∧ Diag x ∧
    972*P₂ x=89 ∧ ∃ j : Fin 210, Protected x j := by
  refine ⟨starState,star_data.1.1,star_data.1.2.1,?_,star_data.2,phIndex,protected_star⟩
  rw [←phStar]
  exact phDiag _ _ (by norm_num) (Real.sq_sqrt (by norm_num))

theorem protected_phase : ∃ x : Input, N x = 1 ∧ P₁ x = 7/54 ∧ Diag x ∧
    972*P₂ x = 77 ∧ Protected x phIndex ∧ Eqns x (27/10) ∧ ∀ k, ¬Slope x k := by
  let a := 3 * Complex.I
  let b := Real.sqrt (1/18)
  have ha : ‖a‖^2 = 9 := by norm_num [a]
  have hb : b^2 = 1/18 := Real.sq_sqrt (by norm_num)
  have hr : a.re = 0 := by simp [a]
  have hi : a.im ≠ 0 := by norm_num [a]
  obtain ⟨n,p⟩ := phData a b ha hb
  refine ⟨phState a b,n,p,phDiag _ _ ha hb,?_,phProtected _ _ ha hb,?_,phNoSlope _ _ ha hb hi⟩
  · rw [phScore _ _ ha hb,hr]; ring
  · simpa only [hr,zero_div,sub_zero,mul_one] using phEqns _ _ ha hb

end Ten
#check Ten.phIndexBlade
#print axioms Ten.phIndexBlade
#check Ten.phDisjoint
#print axioms Ten.phDisjoint
#check Ten.phBoundary
#print axioms Ten.phBoundary
#check Ten.phProtected
#print axioms Ten.phProtected
#check Ten.phStar
#print axioms Ten.phStar
#check Ten.protected_star
#print axioms Ten.protected_star
#check Ten.protected_reference
#print axioms Ten.protected_reference
#check Ten.protected_phase
#print axioms Ten.protected_phase
