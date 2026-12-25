import ReturnChart

noncomputable section
namespace LinearF
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single Rest BasisF Finset
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 4500000

/-- The measured maximum singles out one pair of four-sets, in the chosen basis. -/
theorem peak_bound (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (b : 89 < 972*P₂ x) : (972*P₂ x-89)/200000000000 < maxOne x := by
  let m : ℝ := 1/153090
  have mp : 0 < m := by unfold m; norm_num
  by_contra! h
  have small : maxOne x ≤ m^2 := by unfold m;linarith only [h,unrestrictedTight x n p]
  let g (i : Fin 210) := m < ‖x i‖^2
  have hs : stay x g = heavy x m := by
    funext k
    unfold stay heavy g
    by_cases t : m < ‖x k‖^2 <;> simp [t]
  have hg : gone x g = BasisF.light x m := by
    funext k
    unfold gone BasisF.light g
    by_cases t : m < ‖x k‖^2 <;> simp [t]
  have d : N (gone x g) ≤ 1/729 := by
    rw [hg]
    refine (discarded x m mp.le).trans ?_
    unfold m; norm_num
  obtain ⟨z,u,hz⟩ := return_original x n p b g d (by rw [hs]; exact cut_clean x m mp.le small)
  have nn : 0 ≤ maxOne x :=
    (one_nonneg x (∅,∅)).trans (le_sup' (Single.term x) (mem_univ _))
  have loss : m*(N x-N z) ≤ 210 * maxOne x := by
    rw [N,N,←sum_sub_distrib,mul_sum]
    calc
      _ ≤ ∑ _ : Fin 210, maxOne x := by
        refine sum_le_sum fun k _ => ?_
        by_cases e : z k = x k
        · simpa only [e,sub_self,mul_zero] using nn
        obtain ⟨B,hB,v⟩ := (hz k e).2
        rw [hs] at hB
        have a := heavy_bound x m B hB
        have t : Single.term x ((numbering k).val,B) ≤ maxOne x :=
          le_sup' (Single.term x) (mem_univ _)
        simp only [Single.term,if_pos v,load_at,Equiv.symm_apply_apply] at t
        linarith only [mul_le_mul_of_nonneg_left a.le (sq_nonneg ‖x k‖),t,
          mul_nonneg mp.le (sq_nonneg ‖z k‖)]
      _ = _ := by simp
  rw [n] at loss
  unfold m at loss
  linarith only [u,h,loss,b]

end LinearF
#check LinearF.peak_bound
#print axioms LinearF.peak_bound
