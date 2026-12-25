import TightCut

noncomputable section
namespace LinearF
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single Rest BasisF Finset
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 4500000

/-- Nonnegative charges may be summed over the 210 four-sets only. -/
theorem bill (x : Input) (c : Tile → Tile → ℝ)
    (pos : ∀ A B, 0 ≤ c A B)
    (sym : ∀ A B, c A B + c B A ≤ Single.term x (A,B)) :
    2 * (∑ k : Fin 210, ∑ B, c (numbering k).val B) ≤ oneMass x := by
  let f (A : Tile) := ∑ B, c A B
  have e : (∑ k, f (numbering k).val) ≤ ∑ A, f A := by
    let a (k : Fin 210) := (numbering k).val
    have h : Set.InjOn a (univ : Finset (Fin 210)) :=
      fun _ _ _ _ eq => numbering.injective (Subtype.ext eq)
    rw [←sum_image h]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun A _ _ => sum_nonneg fun B _ => pos A B
  refine (mul_le_mul_of_nonneg_left e (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  unfold f oneMass
  rw [Fintype.sum_prod_type,two_mul]
  have z : (∑ A, ∑ B, c B A) = ∑ A, ∑ B, c A B := sum_comm
  conv_lhs => rhs; rw [←z]
  rw [←sum_add_distrib]
  exact sum_le_sum fun A _ => by rw [←sum_add_distrib]; exact sum_le_sum fun B _ => sym A B

def row (x : Input) (A : Tile) := ∑ B, Single.term x (A,B)

theorem row_pos (x : Input) (A : Tile) : 0 ≤ row x A :=
  sum_nonneg fun _ _ => one_nonneg _ _

theorem row_cover (x : Input) (A B : Tile) (h : hits A B = 1) :
    ‖load x A‖^2 * ‖load x B‖^2 ≤ row x A := by
  have e := single_le_sum (f:=fun B => Single.term x (A,B)) (fun _ _ => one_nonneg x _) (mem_univ B)
  unfold hits at h
  simpa only [Single.term,if_pos h] using e

theorem row_budget (x : Input) : (∑ k, row x (numbering k).val) ≤ oneMass x := by
  have e := bill x (fun A B => Single.term x (A,B)/2)
    (fun A B => div_nonneg (one_nonneg x _) (by norm_num)) (fun A B => by
      simp only [Single.term,inter_comm B A,mul_comm (‖load x B‖^2),add_halves,le_refl])
  simp only [← sum_div,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at e
  unfold row;linarith only [e]

def greedy (x : Input) (m : ℝ) : Mask := fun i =>
  m < ‖x i‖^2 ∧ row x (numbering i).val < (‖x i‖^2)^2

theorem kept (x : Input) (m : ℝ) (A : Tile) (h : load (stay x (greedy x m)) A ≠ 0) :
    m < ‖load x A‖^2 ∧ row x A < (‖load x A‖^2)^2 := by
  have e : A.card = 4 := by by_contra er;exact h (load_grade _ _ er)
  rw [load_at _ (⟨A,e⟩ : Purity16.Blade)] at h ⊢
  unfold stay at h
  split at h
  · rename_i k
    unfold greedy at k
    rwa [Equiv.apply_symm_apply] at k
  contradiction

theorem independent (x : Input) (m : ℝ) : ¬ Meet (stay x (greedy x m)) 1 := by
  rintro ⟨A,B,a,b,w⟩
  have c := (row_cover x A B w).trans_lt (kept x m A a).2
  have d := (row_cover x B A (by unfold hits;rw [inter_comm,w])).trans_lt (kept x m B b).2
  rcases le_total (‖load x A‖^2) (‖load x B‖^2) with e|e
  · rw [sq (‖load x A‖^2)] at c
    exact c.not_ge (mul_le_mul_of_nonneg_left e (sq_nonneg _))
  rw [sq (‖load x B‖^2)] at d
  exact d.not_ge (mul_le_mul_of_nonneg_left e (sq_nonneg _))

theorem greedy_bound (x : Input) (m : ℝ) (hm : 0 < m) :
    4*m*N (gone x (greedy x m)) ≤ 210*(4*m^2) + oneMass x := by
  rw [N,mul_sum]
  have e : (∑ _ : Fin 210, 4*m^2) = 210*(4*m^2) := by simp
  rw [← e]
  refine le_trans ?_ (add_le_add (le_refl _) (row_budget x))
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have z := row_pos x (numbering i).val
  unfold gone
  split
  · simp only [norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero]
    positivity
  rename_i h
  by_cases b : m < ‖x i‖^2
  · have l : (‖x i‖^2)^2 ≤ row x (numbering i).val := le_of_not_gt (fun k => h ⟨b,k⟩)
    linarith only [l,sq_nonneg (‖x i‖^2-2*m)]
  linarith only [z,mul_le_mul_of_nonneg_left (le_of_not_gt b) hm.le]

end LinearF
#check LinearF.bill
#print axioms LinearF.bill
#check LinearF.row_pos
#print axioms LinearF.row_pos
#check LinearF.row_cover
#print axioms LinearF.row_cover
#check LinearF.row_budget
#print axioms LinearF.row_budget
#check LinearF.kept
#print axioms LinearF.kept
#check LinearF.independent
#print axioms LinearF.independent
#check LinearF.greedy_bound
#print axioms LinearF.greedy_bound
