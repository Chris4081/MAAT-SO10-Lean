import Dual89.Variance
noncomputable section
namespace Dual89
open BFProj FourCut Purity16 Fock16
set_option maxHeartbeats 4800000

open Paper16 PairLift PairBox Attack91 NaturalOrbitals Matrix
open scoped ComplexOrder
set_option maxRecDepth 9000

lemma entry_value (x : PairAmp) (i : Orb) :
    ∃ j, Attack91.spectrum (lift x) i = degree x (block j) := by
  let e : Orb ≃ Orb := (finCongr (Fintype.card_fin 10).symm).trans
    (Fintype.equivOfCardEq (Fintype.card_fin _))
  let h := (Attack91.positive (lift x)).isHermitian
  have diag : rho (tensor (load (lift x))) =
      diagonal (fun j => (degree x (block j) : ℂ)/4) := by
    ext a b : 1
    rw [diagonal_apply]
    have w := entry x a b
    change 4 * rho (tensor (load (lift x))) a b = _ at w
    split <;> rename_i eq
    · rw [if_pos eq] at w
      linear_combination w / 4
    · rw [if_neg eq] at w
      linear_combination w / 4
  have hmem := (spectrum.algebraMap_mem_iff ℂ).mpr (h.eigenvalues_mem_spectrum_real (e i))
  rw [congrArg (_root_.spectrum ℂ) diag,spectrum_diagonal] at hmem
  obtain ⟨j,hj⟩ := hmem
  refine ⟨j,?_⟩
  have k : degree x (block j) / 4 = h.eigenvalues (e i) := by
    change (degree x (block j) : ℂ)/4 = (h.eigenvalues (e i) : ℂ) at hj
    exact_mod_cast hj
  unfold Matrix.IsHermitian.eigenvalues e at k
  rw [Equiv.trans_apply,Equiv.symm_apply_apply] at k
  change _ = (Attack91.positive (lift x)).isHermitian.eigenvalues₀
    (Fin.cast (Fintype.card_fin 10).symm i) at k
  unfold Attack91.spectrum
  linarith only [k]

lemma sort_values (f : Orb → ℝ) (o : Antitone f) (tr : ∑ i, f i = 4)
    (vals : ∀ i, f i = 2/3 ∨ f i = 2/9) :
    (∑ i : Fin 4, f (DeletionFock16.first i)) = 8/3 := by
  have hi (i : Orb) : f i ≤ 2/3 := by rcases vals i with h|h <;> linarith only [h]
  have at3 : f 3 = 2/3 := by
    rcases vals 3 with h|h
    · exact h
    have tail (i : Orb) (le : 3 ≤ i) : f i ≤ 2/9 := (o le).trans_eq h
    simp [Fin.sum_univ_succ] at tr
    linarith only [tr,hi 0,hi 1,hi 2,h,tail 4 (by decide),tail 5 (by decide),
      tail 6 (by decide),tail 7 (by decide),tail 8 (by decide),tail 9 (by decide)]
  have all4 (i : Fin 4) : f (DeletionFock16.first i) = 2/3 :=
    le_antisymm (hi _) (at3 ▸ o (show DeletionFock16.first i ≤ (3:Orb) by fin_cases i <;> decide))
  simp [all4]
  norm_num

theorem attained :
    ∃ x : Input, (∑ i, ‖x i‖^2) = 1 ∧ P₁ x = 7/54 ∧ L₄ x = 8/3 ∧ P₂ x = 89/972 := by
  let t : ℝ := Real.sqrt (1/18)
  have s : t^2 = 1/18 := Real.sq_sqrt (by norm_num)
  obtain ⟨a,p⟩ := model t s
  have g : gap (witness t) := by
    simp [gap,degree,witness]
    all_goals constructor <;> linarith only [s]
  obtain ⟨u,h,_,q⟩ := realizes _ _ a g
  refine ⟨_,u,h,?_,q.trans p⟩
  obtain ⟨_,_,_,_,eq,_,tr,_⟩ := frame _ u
  rw [eq] at tr
  apply sort_values _ (ordered _) tr
  intro i
  obtain ⟨j,ej⟩ := entry_value (witness t) i
  rw [ej]
  generalize block j = b
  fin_cases b
  · left; change (3*t)^2+t^2+t^2+t^2 = 2/3;linarith only [s]
  · left; change (3*t)^2+t^2+t^2+t^2 = 2/3;linarith only [s]
  all_goals right; change t^2+t^2+t^2+t^2 = 2/9;linarith only [s]

end Dual89
#print axioms Dual89.entry_value
#print axioms Dual89.sort_values
#print axioms Dual89.attained
