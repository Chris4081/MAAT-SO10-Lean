import Ten.ELNorm

/- Compare two four-orbital sums in a single square completion. At an
   intersection the two signed weights have a nonpositive cross term,
   so omitting it gives a uniform upper bound, including A = B. -/
noncomputable section
namespace Ten
open FieldHessian Paper16 Purity16 Fock16 Connect
set_option maxHeartbeats 6500000

theorem bladeWindow (x : Input) (n : N x = 1) (dg : Diag x)
    (A B : Finset Orb) (a : A.card = 4) (b : B.card = 4) :
    12/5 * (occSum x A - 56/27) + (56/27 - occSum x B) ≤ 129524/47925 := by
  have tr : ∑ i, t x i = 4 := by
    change ∑ i, ‖take i (load x)‖^2 = _
    rw [trace_take _ (load_grade _),load_norm,show ∑ i, ‖x i‖^2 = 1 from n];norm_num
  let c : ℝ := 10/71
  let u : ℝ := 24/71
  let d : ℝ := 114/355
  have e : 0 ≤ ∑ i, (t x i ^ 2 - 2*d*t x i + d^2 -
      2*u*(if i ∈ A then t x i else 0) + (if i ∈ A then u^2+2*u*d else 0) +
      2*c*(if i ∈ B then t x i else 0) + (if i ∈ B then c^2-2*c*d else 0)) := by
    refine Finset.sum_nonneg fun i _ => ?_
    have q : 0 ≤ u*c := by unfold u c; norm_num
    by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> simp only [ha,hb,if_true,if_false]
    · linarith only [sq_nonneg (t x i - d - u + c),q]
    · linarith only [sq_nonneg (t x i - d - u)]
    · linarith only [sq_nonneg (t x i - d + c)]
    · linarith only [sq_nonneg (t x i - d)]
  unfold Diag at dg
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,a,b,Finset.card_univ,
    nsmul_eq_mul,tr,dg,show Fintype.card Orb = 10 from rfl] at e
  change 12/5 * ((∑ i ∈ A, t x i) - 56/27) + (56/27 - ∑ i ∈ B, t x i) ≤ 129524/47925
  unfold c u d at e
  linarith only [e]

theorem var_cap_exact (x : Input) (n : N x = 1) (dg : Diag x) :
    Var x ≤ (5/48)*(129524/47925)^2 := by
  obtain ⟨j,_,top⟩ := Finset.exists_max_image Finset.univ
    (fun j => occSum x (numbering j).val) Finset.univ_nonempty
  let A := (numbering j).val
  let L := occSum x A
  let l := 56/27 + 12/5 * (L - 56/27) - 129524/47925
  have mean : (∑ B, occSum x B * ‖load x B‖^2) = 56/27 := by
    rw [occMoment]
    simpa only [Diag,t,sq] using dg
  have total : (∑ B, ‖load x B‖^2) = 1 := by rw [← EuclideanSpace.norm_sq_eq,load_norm];exact n
  have v : (∑ B, (occSum x B)^2 * ‖load x B‖^2) ≤
      ∑ B, ((l+L)*(occSum x B * ‖load x B‖^2) - l*L*‖load x B‖^2) := by
    refine Finset.sum_le_sum fun B _ => ?_
    by_cases card : B.card = 4
    · have low : l ≤ occSum x B := by
        unfold l L
        linarith only [bladeWindow x n dg A B (numbering j).property card]
      have high : occSum x B ≤ L := by
        have m := top (numbering.symm ⟨B,card⟩) (Finset.mem_univ _)
        rw [Equiv.apply_symm_apply] at m
        exact m
      linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr low) (sub_nonneg.mpr high))
        (sq_nonneg ‖load x B‖)]
    · simp [load_grade _ B card]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,mean,total] at v
  rw [varMoment x n dg]
  unfold l at v
  linarith only [v,sq_nonneg (12/5*(L-56/27) - 129524/47925/2)]

theorem var_cap (x : Input) (n : N x = 1) (dg : Diag x) : Var x ≤ 761/1000 :=
  (var_cap_exact x n dg).trans (by norm_num)

end Ten
#check Ten.bladeWindow
#print axioms Ten.bladeWindow
#check Ten.var_cap_exact
#print axioms Ten.var_cap_exact
#check Ten.var_cap
#print axioms Ten.var_cap
