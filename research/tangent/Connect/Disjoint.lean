import Connect.Endpoint

/- A nonzero exterior square forces two disjoint blades in the original
   support. The argument does not assume a special orbital basis. -/
noncomputable section
namespace Connect
open FieldHessian Paper16 Purity16 Fock16 DeletionFock16
set_option maxHeartbeats 4200000

theorem wedge_pair (x : Input) (w : 0 < W x) :
    ∃ A B : Finset Orb, Disjoint A B ∧ load x A ≠ 0 ∧ load x B ≠ 0 := by
  by_contra! h
  have vanish (i j : Orb) : pair (put i (load x)) (put j (load x)) = 0 := by
    rw [pair_formula]
    apply Finset.sum_eq_zero
    intro s _
    have sep : Disjoint (s.erase i) (sᶜ.erase j) := by
      apply Finset.disjoint_left.mpr
      intro k a b
      exact (Finset.mem_compl.mp (Finset.mem_of_mem_erase b)) (Finset.mem_of_mem_erase a)
    by_cases zero : load x (s.erase i) = 0
    · simp [put_at,zero]
    · have also := h _ _ sep zero
      simp [put_at,also]
  unfold W Geom16.W at w
  rw [← split_total] at w
  simp [vanish] at w

theorem disjoint_occ (x : Input) (n : N x = 1) (A B : Finset Orb)
    (h : Disjoint A B) :
    (∑ i ∈ A, CPair.occ (load x) i) + (∑ i ∈ B, CPair.occ (load x) i) ≤ 4 := by
  have total : ∑ i, CPair.occ (load x) i = 4 := by
    simp only [CPair.occ,trace_take _ (load_grade x),load_norm,Nat.cast_ofNat]
    unfold N at n
    rw [n,mul_one]
  rw [← Finset.sum_union h,← total]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)

end Connect
#check Connect.wedge_pair
#print axioms Connect.wedge_pair
#check Connect.disjoint_occ
#print axioms Connect.disjoint_occ
