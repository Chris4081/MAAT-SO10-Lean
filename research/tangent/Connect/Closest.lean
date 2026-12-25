import Better.Choice
import Global.Attainment

/- Finite-dimensional minimization over the orbital matrices, with a
   nonuniqueness control. No canonical choice of the matrix is asserted. -/
noncomputable section
namespace Connect
open Orbit16 Paper16 Purity16 Orbit89 AffineAttainment
open scoped ComplexConjugate
set_option maxHeartbeats 3200000

theorem unitary_compact : IsCompact {U : Matrix10 | Unitary16.Unitary U} := by
  have closed : IsClosed {U : Matrix10 | Unitary16.Unitary U} := by
    change IsClosed {U : Matrix10 | ∀ i j, ∑ k, conj (U k i)*U k j = if i=j then 1 else 0}
    simp only [Set.setOf_forall]
    refine isClosed_iInter fun i => isClosed_iInter fun j => ?_
    apply isClosed_eq _ continuous_const
    apply continuous_finset_sum
    intro k _
    have cm (i : Orb) : Continuous (fun U : Matrix10 => U k i) :=
      (continuous_apply i).comp (continuous_apply k)
    exact (cm i).star.mul (cm j)
  refine (isCompact_closedBall (0 : Matrix10) 1).of_isClosed_subset closed ?_
  intro U hu
  change Unitary16.Unitary U at hu
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)]
  intro k
  rw [pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)]
  intro i
  have h := hu i i
  rw [if_pos rfl] at h
  simp only [Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_sum, Complex.ofReal_eq_one] at h
  have le := Finset.single_le_sum (f:=fun a => ‖U a i‖^2)
      (fun a _ => sq_nonneg _) (Finset.mem_univ k)
  rw [h] at le
  nlinarith only [le]

theorem moves_continuous (x : Input) (i : Fin 210) :
    Continuous (fun U : Matrix10 => Cut16.move U x i) := by
  unfold Cut16.move compress
  apply continuous_const.mul
  unfold Unitary16.act
  apply continuous_finset_sum
  intro y _
  apply Continuous.mul _ continuous_const
  apply continuous_finset_prod
  intro j _
  exact (continuous_apply _).comp (continuous_apply _)

theorem closest (x : Input) :
    ∃ U : Matrix10, Unitary16.Unitary U ∧ ∀ V : Matrix10, Unitary16.Unitary V →
      (∑ i, ‖Cut16.move U x i - starState i‖^2) ≤ ∑ i, ‖Cut16.move V x i - starState i‖^2 := by
  have c : Continuous (fun U : Matrix10 => ∑ i, ‖Cut16.move U x i - starState i‖^2) :=
    continuous_finset_sum _ (fun i _ => ((moves_continuous x i).sub continuous_const).norm.pow 2)
  obtain ⟨U,hu,h⟩ := unitary_compact.exists_isMinOn ⟨idFrame,id_unitary⟩ c.continuousOn
  exact ⟨U,hu,fun _ hv => h hv⟩

end Connect
#check Connect.unitary_compact
#print axioms Connect.unitary_compact
#check Connect.moves_continuous
#print axioms Connect.moves_continuous
#check Connect.closest
#print axioms Connect.closest
