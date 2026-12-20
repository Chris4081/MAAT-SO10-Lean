import Upper96.Maximum

noncomputable section
namespace MAAT.Fock.Cap
open MAAT.Cone MAAT.Heavy MAAT.Fock.Tail MAAT.Fock.Cut MAAT.Fock.Rigidity MAAT.Fermion
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

lemma first_sector (X : Four) :
    br (amp0 (Cut.block X 4)) (amp0 X)=massAt X 4 ∧
    br (weightedOp X (amp0 X)) (amp0 (Cut.block X 4))=Cut.H X*massAt X 4 := by
  let A := Cut.block X 4
  have b : br (amp0 (Cut.block X 4)) (amp0 X)=massAt X 4 := by
    rw [massAt,← amp_norm,en]
    apply Finset.sum_congr rfl
    intro s _
    rw [amp_block]
    split <;> simp
  refine ⟨b,?_⟩
  have c (i : Axis) : br (mask i (amp0 X)) (amp0 A) = T A i i := by
    rw [one_mass]
    apply Finset.sum_congr rfl
    intro s _
    simp only [A,mask,amp_block]
    split_ifs <;> simp
  have top (i : Axis) (hi : 6 ≤ i.val) : T A i i=massAt X 4 := by
    rw [← c,← b,br_flip]
    apply Finset.sum_congr rfl
    intro s _
    have h : deg s=4 → i ∈ s := by
      fin_cases i <;> norm_num at hi <;>
        simp only [deg,hit] <;> split_ifs <;> simp_all
    by_cases q : deg s=4
    · simp [A,mask,h q]
    · simp [A,amp_block,q]
  have low (i : Axis) (hi : i.val < 6) : T A i i=0 := by
    have sum := axis_total A
    have e (i : Axis) : 0 ≤ T A i i := (contraction_diagonal _ _).1
    have list : (∑ j, T A j j) = T A 0 0+T A 1 1+T A 2 2+T A 3 3+T A 4 4+
        T A 5 5+T A 6 6+T A 7 7+T A 8 8+T A 9 9 := by
      simp only [Axis,Fin.sum_univ_succ,add_assoc,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
      rfl
    rw [list,top 6 (by decide),top 7 (by decide),top 8 (by decide),top 9 (by decide)] at sum
    change _ = 4*massAt X 4 at sum
    have ih : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by fin_cases i <;> first | decide | norm_num at hi
    rcases ih with rfl|rfl|rfl|rfl|rfl|rfl <;> linarith only [sum,e 0,e 1,e 2,e 3,e 4,e 5]
  rw [weightedOp,br_sum]
  change ∑ i, br (T X i i • mask i (amp0 X)) (amp0 A) = _
  simp only [br_smul,c]
  have eval (f : Axis → ℝ) : ∑ i, f i = f 0+f 1+f 2+f 3+f 4+f 5+f 6+f 7+f 8+f 9 := by
    simp only [Axis,Fin.sum_univ_succ,add_assoc,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    rfl
  rw [eval,low 0 (by decide),low 1 (by decide),low 2 (by decide),low 3 (by decide),
    low 4 (by decide),low 5 (by decide),top 6 (by decide),top 7 (by decide),top 8 (by decide),
    top 9 (by decide),Cut.H]
  ring

lemma first_product (X : Four) :
    br (mix (Cut.block X 4) X) (oct0 X) =
    br (mix (Cut.block X 0) (Cut.block X 4)) (core X) := by
  have z : mix (Cut.block X 4) X = mix (Cut.block X 0) (Cut.block X 4) := by
    rw [mix_comm]
    conv_lhs => lhs; rw [fields X]
    funext s
    have h := limit s
    have ht (i : ℕ) (u : 0 < i) := mix_layer X i 4 s (by omega)
    simp only [mix_add,Pi.add_apply,ht 1 (by decide),ht 2 (by decide),
      ht 3 (by decide),ht 4 (by decide),add_zero]
  rw [z]
  apply Finset.sum_congr rfl
  intro s _
  by_cases h : deg s=4
  · simp [core,h]
  · simp [mix_layer X 0 4 s h]

end MAAT.Fock.Cap
