import Seven.LocalReal
import Seven.Singles

noncomputable section
namespace Seven
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 8500000

open PairLift (blade)

theorem inactive (b : ℝ) (j : Fin 210) (o : ¬∃ i : Fin 10, blade i = (numbering j).val)
    (m : ℝ) : mismatch (phState (-3) b) m j = 0 := by
  have off : ∀ i : Fin 10, blade i ≠ (numbering j).val := not_exists.mp o
  have z : phState (-3) b j = 0 := phOutside (-3) b _ off
  rw [mismatch,(realSupport b j).2 off,z,map_zero,mul_zero,sub_zero]

theorem local_zero (b : ℝ) (hb : b^2 = 1/18) (A : Finset Orb) (a : A ∈ triples) :
    ∃ m : ℝ, loss (phState (-3) b) m A = 0 := by
  by_cases on : ∃ j ∈ row A, ∃ i : Fin 10, blade i = (numbering j).val
  · obtain ⟨j,h,u⟩ := on
    obtain ⟨m,e⟩ := single_fit b hb j u (realSupport b j).1
    refine ⟨m,(loss_eq ..).mpr ?_⟩
    intro l g
    by_cases v : ∃ i : Fin 10, blade i = (numbering l).val
    · rwa [←single_row A a j l h g u v]
    exact inactive b l v m
  exact ⟨0,(loss_eq ..).mpr fun j h => inactive b j (fun u => on ⟨j,h,u⟩) 0⟩

theorem independent_zero (b : ℝ) (hb : b^2 = 1/18) :
    independentLoss (phState (-3) b) = 0 := by
  refine Finset.sum_eq_zero fun A a => ?_
  obtain ⟨m,e⟩ := local_zero b hb A a
  let x := phState (-3) b
  apply le_antisymm _ (loss_nonneg ..)
  linarith only [e,row_center x A m,mul_nonneg (inertia_nonneg x A) (sq_nonneg (m-fit x A))]

/-- Exchanging the row and multiplier quantifiers fails even on a real
    paired field satisfying every one-orbital equation in this frame. -/
theorem tensorQuantifiers :
    ∃ ψ : State, Alternating ψ ∧ normalized ψ ∧ p₁ ψ = 7/54 ∧ 972*p₂ ψ = 65 ∧
      Diag (compress ψ) ∧ Eqns (compress ψ) (27/5) ∧
      (∀ A ∈ triples, ∃ m : ℝ, loss (compress ψ) m A = 0) ∧
      (¬∃ m : ℝ, ∀ A ∈ triples, loss (compress ψ) m A = 0) ∧
      independentLoss (compress ψ) = 0 ∧
      ∀ m : ℝ, disagreement (compress ψ) m = 64/405 + (m-2/5)^2*(1280/729) := by
  let b := Real.sqrt (1/18)
  have ha : ‖(-3:ℂ)‖^2 = 9 := by norm_num
  have hb : b^2 = 1/18 := Real.sq_sqrt (by norm_num)
  let x := phState (-3) b
  obtain ⟨n,p⟩ := phData (-3) b ha hb
  have d := phDiag (-3) b ha hb
  have score : 972*P₂ x = 65 := by rw [phScore _ _ ha hb]; norm_num
  refine ⟨tensor (load x),tensor_alt _,(tensor_norm _ (load_grade _)).trans
    ((load_norm _).trans n),p,score,?_⟩
  rw [compress_tensor]
  have budget (m : ℝ) : ∑ A ∈ triples, loss x m A =
       64/405 + (m-2/5)^2*(1280/729) := by
    rw [total_loss,residualExact _ _ ha hb]
    norm_num
    ring
  have same := phEqns (-3) b ha hb
  norm_num at same
  refine ⟨d,same,local_zero b hb,?_,independent_zero b hb,?_⟩
  · rintro ⟨m,h⟩
    have z := Finset.sum_eq_zero h
    rw [budget] at z
    linarith only [z,sq_nonneg (m-2/5)]
  intro m
  have both := budget m
  rw [split,independent_zero b hb,zero_add] at both
  exact both

end Seven
#check Seven.inactive
#print axioms Seven.inactive
#check Seven.local_zero
#print axioms Seven.local_zero
#check Seven.independent_zero
#print axioms Seven.independent_zero
#check Seven.tensorQuantifiers
#print axioms Seven.tensorQuantifiers
