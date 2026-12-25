import Seven.Variation

noncomputable section
namespace Seven
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 8500000

/-- The full gradient is recovered, including its phase. -/
def ascent (x : Input) (m : ℝ) : Input := fun j => conj (mismatch x m j)

theorem variational (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (k : ℝ) (u : Input) :
    variation x k u / 18 - N u + N (u - ascent x (mu k)) = residualSq x (mu k) := by
  have e : residualSq x (mu k) = ∑ j, ‖mismatch x (mu k) j‖^2 := by
    have d := total_loss x (mu k)
    unfold loss at d
    rw [double_count] at d
    linarith only [d]
  have add : variation x k u = ∑ j, 36*((u j)*mismatch x (mu k) j).re := by
    conv_lhs => rw [←expand u,variationSum]
    exact Finset.sum_congr rfl fun j _ => single_variation x n p dg k j _
  rw [e,add,N,N,Finset.sum_div,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Pi.sub_apply,ascent]
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem duality (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (k : ℝ) :
    IsGreatest {z : ℝ | ∃ u : Input, variation x k u / 18 - N u = z}
      (residualSq x (mu k)) := by
  refine ⟨⟨ascent x (mu k), ?_⟩, ?_⟩
  · have h := variational x n p dg k (ascent x (mu k))
    simpa [N] using h
  rintro z ⟨u,rfl⟩
  rw [←variational x n p dg k u]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem loss_move_le (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (k : ℝ) (U : Matrix10) (hu : Unitary16.Unitary U)
    (d : Diag (Cut16.move U x)) :
    residualSq x (mu k) ≤ residualSq (Cut16.move U x) (mu k) := by
  obtain ⟨v,hv⟩ := (duality x n p dg k).1
  apply (duality _ ((Cut16.norm_preserved U hu _).trans n)
    ((Cut16.unchanged U hu _).1.trans p) d k).2
  refine ⟨Cut16.move U v, ?_⟩
  rw [variation,responseMove U hu,normalMove U hu,show N (Cut16.move U v) = N v from Cut16.norm_preserved U hu v]
  exact hv

/-- Natural frames need not be unique. Their total defect is identical. -/
theorem invariant (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (m : ℝ) (U : Matrix10) (hu : Unitary16.Unitary U)
    (d : Diag (Cut16.move U x)) :
    ∑ A ∈ triples, loss (Cut16.move U x) m A = ∑ A ∈ triples, loss x m A := by
  let k := 9-9*m
  obtain ⟨V,hv,left⟩ := undo U hu
  have b := loss_move_le _ ((Cut16.norm_preserved U hu x).trans n)
    ((Cut16.unchanged U hu x).1.trans p) d k V hv (by rw [left];exact dg)
  rw [left] at b
  rw [total_loss,total_loss,←show mu k = m by unfold mu k; ring,
    le_antisymm b (loss_move_le x n p dg k U hu d)]

end Seven
#check Seven.variational
#print axioms Seven.variational
#check Seven.duality
#print axioms Seven.duality
#check Seven.loss_move_le
#print axioms Seven.loss_move_le
#check Seven.invariant
#print axioms Seven.invariant
