import ReturnChart
import Charges

noncomputable section
namespace LinearF
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single Rest BasisF Finset
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 4500000

open Classical in
def pay (x y : Input) (A B : Tile) :=
  if load y A = 0 ∧ load y B ≠ 0 then Single.term x (A,B) else 0

theorem invoices (x y : Input) :
    2 * (∑ k, ∑ B, pay x y (numbering k).val B) ≤ oneMass x := by
  refine bill _ _ (fun A B => by unfold pay;split;exact one_nonneg _ _;exact le_rfl) ?_
  intro A B
  have e : Single.term x (B,A) = Single.term x (A,B) := by
    simp only [Single.term,inter_comm B A,mul_comm (‖load x B‖^2)]
  unfold pay
  rw [e]
  split <;> split
  · grind
  · simp
  · simp
  simpa only [zero_add] using one_nonneg x (A,B)

theorem mass_bound (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (b : 89 < 972*P₂ x) : (972*P₂ x-89)/540000000 < oneMass x := by
  let m : ℝ := 1/171000
  have mp : 0 < m := by unfold m; norm_num
  by_contra! h
  have d : N (gone x (greedy x m)) ≤ 1/729 := by
    have e := greedy_bound x m mp
    unfold m at e ⊢
    linarith only [e,h,unrestrictedTight x n p]
  let a := stay x (greedy x m)
  obtain ⟨z,u,hz⟩ := return_original x n p b _ d (independent x m)
  have nn (A B : Tile) : 0 ≤ pay x a A B := by
    unfold pay
    split
    · exact one_nonneg _ _
    exact le_rfl
  have loss : m * (N x - N z) ≤ ∑ k, ∑ B, pay x a (numbering k).val B := by
    rw [N,N,←sum_sub_distrib,mul_sum]
    refine sum_le_sum fun k _ => ?_
    by_cases e : z k = x k
    · rw [e,sub_self,mul_zero]
      exact sum_nonneg fun B _ => nn _ _
    obtain ⟨h0,B,hB,v⟩ := hz k e
    have t := (kept x m B hB).1
    refine le_trans ?_ (single_le_sum (f:=pay x a (numbering k).val) (fun B _ => nn _ _) (mem_univ B))
    rw [pay,if_pos (show load a (numbering k).val = 0 ∧ load a B ≠ 0 from ⟨h0,hB⟩)]
    simp only [Single.term,if_pos v,load_at,Equiv.symm_apply_apply]
    linarith only [mul_le_mul_of_nonneg_left t.le (sq_nonneg ‖x k‖),
      mul_nonneg mp.le (sq_nonneg ‖z k‖)]
  rw [n] at loss
  unfold m at loss
  linarith only [loss,invoices x a,u,h,b]

end LinearF
#check LinearF.invoices
#print axioms LinearF.invoices
#check LinearF.mass_bound
#print axioms LinearF.mass_bound
