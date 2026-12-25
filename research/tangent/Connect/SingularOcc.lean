import Connect.Endpoint

/- Vary one occupied determinant directly. The same direction controls the
   norm and all ten occupations, without requiring a natural orbital basis. -/
noncomputable section
namespace Connect
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16
set_option maxHeartbeats 6200000

theorem occChange (x : Input) (A : Finset Orb) (ha : load x A ≠ 0) :
    ∃ u : Input, (∀ t : ℝ, N (line x u t) = N x + (2*t+t^2)*‖load x A‖^2) ∧
      ∀ (t : ℝ) (i : Orb), CPair.occ (load (line x u t)) i = CPair.occ (load x) i +
        (2*t+t^2)*‖load x A‖^2 * (if i ∈ A then 1 else 0) := by
  let u : Input := fun j => if (numbering j).val = A then x j else 0
  have card : A.card = 4 := by
    by_contra hn
    exact ha (load_grade x A hn)
  have coeff (t : ℝ) (s : Finset Orb) :
      ‖load (line x u t) s‖^2 = ‖load x s‖^2 +
        (if s=A then (2*t+t^2)*‖load x A‖^2 else 0) := by
    by_cases h : s = A
    · subst s
      have e : load (line x u t) A = ((1+t : ℝ) : ℂ)*load x A := by
        rw [load_at _ ⟨A,card⟩,load_at x ⟨A,card⟩]
        simp only [line,u,Equiv.apply_symm_apply,if_true,Complex.ofReal_add,Complex.ofReal_one]
        ring
      rw [e,if_pos rfl,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
      ring
    rw [if_neg h,add_zero]
    by_cases hs : s.card = 4
    · rw [load_at _ ⟨s,hs⟩,load_at x ⟨s,hs⟩]
      simp only [line,u,Equiv.apply_symm_apply,if_neg h,mul_zero,add_zero]
    · rw [load_grade _ s hs,load_grade x s hs]
  refine ⟨u,fun t => ?_,fun t i => ?_⟩
  · unfold N
    rw [← load_norm,← load_norm,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    simp only [coeff,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  · have term (s : Finset Orb) :
        (if i ∈ s then ‖load (line x u t) s‖^2 else 0) =
          (if i ∈ s then ‖load x s‖^2 else 0) +
            (if s=A then (2*t+t^2)*‖load x A‖^2 * (if i ∈ A then 1 else 0) else 0) := by
      rw [coeff]
      by_cases h : s=A
      · subst s
        by_cases hi : i ∈ A <;> simp [hi]
      · simp only [if_neg h,add_zero]
    rw [CPair.occ_sum,CPair.occ_sum]
    simp only [term,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]

end Connect
#check Connect.occChange
#print axioms Connect.occChange
