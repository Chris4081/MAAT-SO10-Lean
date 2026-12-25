import Orbit89.Weighted
import Orbit89.Block

/- Congruence within the 4+6 decomposition, now allowing arbitrary
   degenerate or zero pair strengths. -/
noncomputable section
namespace Orbit89
open Matrix Purity16 CPair YangOrbit
open scoped ComplexConjugate
set_option maxHeartbeats 4200000
set_option maxRecDepth 8000

def strengths5 (a : Fin 2 → ℝ) (b : Fin 3 → ℝ) : Fin 5 → ℝ :=
  ![a 0,a 1,b 0,b 1,b 2]

theorem weighted_alt (d : Fin 5 → ℝ) : CPair.Alt (weighted d) := by
  have lab : ∀ i j : Orb, (i,j) ∈ edges → i < j := by decide
  intro i j
  unfold weighted
  split_ifs <;> first | ring1 | exact False.elim (lt_asymm (lab i j (by assumption)) (lab j i (by assumption)))

theorem variable_split (a : Fin 2 → ℝ) (b : Fin 3 → ℝ) :
    (Matrix.of (weighted (strengths5 a b))).submatrix splitIndex splitIndex =
    fromBlocks (FullPf.blocks a) 0 0 (FullPf.blocks b) := by
  have labL : ∀ i j : TopRows, (splitIndex (Sum.inl i), splitIndex (Sum.inl j)) ∈ edges ↔
      i.1 = j.1 ∧ i.2 = false ∧ j.2 = true := by decide +kernel
  have labR : ∀ i j : LowRows, (splitIndex (Sum.inr i), splitIndex (Sum.inr j)) ∈ edges ↔
      i.1 = j.1 ∧ i.2 = false ∧ j.2 = true := by decide +kernel
  have negL : ∀ i j, (splitIndex (Sum.inl i), splitIndex (Sum.inr j)) ∉ edges := by decide +kernel
  have negR : ∀ i j, (splitIndex (Sum.inr i), splitIndex (Sum.inl j)) ∉ edges := by decide +kernel
  have L (p : TopRows) : strengths5 a b (PairLift.block (splitIndex (Sum.inl p))) = a p.1 := by
    rcases p with ⟨i,c⟩
    fin_cases i <;> cases c <;> rfl
  have R' (p : LowRows) : strengths5 a b (PairLift.block (splitIndex (Sum.inr p))) = b p.1 := by
    rcases p with ⟨i,c⟩
    fin_cases i <;> cases c <;> rfl
  ext i j
  rcases i with ⟨i,c⟩|⟨i,c⟩ <;> rcases j with ⟨j,e⟩|⟨j,e⟩
  · rw [submatrix_apply,of_apply,weighted,fromBlocks_apply₁₁,FullPf.block_entry]
    cases c <;> cases e <;> simp [labL,L,eq_comm]
    all_goals split_ifs with h <;> first | rfl | rw [h]
  · simp [weighted,negL,negR]
  · simp [weighted,negL,negR]
  · rw [submatrix_apply,of_apply,weighted,fromBlocks_apply₂₂,FullPf.block_entry]
    cases c <;> cases e <;> simp [labR,R',eq_comm]
    all_goals split_ifs with h <;> first | rfl | rw [h]

theorem weighted_weight (d : Fin 5 → ℝ) : wt (weighted d) = ∑ i, d i ^ 2 := by
  have lab : ∀ i j : YangOrbit.R, (YangOrbit.labels i,YangOrbit.labels j) ∈ edges ↔
      i.1 = j.1 ∧ i.2 = false ∧ j.2 = true := by decide +kernel
  have pos : ∀ i : YangOrbit.R, PairLift.block (YangOrbit.labels i) = i.1 := by decide +kernel
  have row (i : YangOrbit.R) :
      ∑ j : Orb, ‖weighted d (YangOrbit.labels i) j‖^2 = d i.1 ^ 2 := by
    rw [← YangOrbit.labels.sum_comp]
    rw [Finset.sum_eq_single (i.1,!i.2)]
    · rcases i with ⟨i,b⟩
      cases b <;> simp [weighted,lab,pos,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    · rintro ⟨j,c⟩ _ ne
      rcases i with ⟨i,b⟩
      by_cases h : i = j
      · subst j
        cases b <;> cases c <;> simp [weighted,lab] at ne ⊢
      · simp [weighted,lab,h,Ne.symm h]
    · simp
  rw [wt,← YangOrbit.labels.sum_comp]
  simp only [row,Fintype.sum_prod_type,Fintype.sum_bool,Finset.sum_add_distrib]
  ring

theorem form_trace (w : CPair.Form) :
    (wt w : ℂ) = Matrix.trace (Matrix.of w * (Matrix.of w)ᴴ)/2 := by
  simp only [wt,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_ofNat,Complex.sq_norm,
    Matrix.trace,diag_apply,Matrix.mul_apply,conjTranspose_apply,of_apply,Complex.star_def,
    Complex.mul_conj]

theorem turn_weight (U : Orbit16.Matrix10) (hu : Unitary16.Unitary U) (w : CPair.Form) :
    wt (YangOrbit.turn U w) = wt w := by
  let V := Matrix.of U
  let W := Matrix.of w
  have col : Vᴴ * V = 1 := by
    ext i j
    rw [Matrix.one_apply]
    exact hu i j
  have orth : Vᵀ * (Vᵀ)ᴴ = 1 := by
    change Vᵀ * (Vᴴ)ᵀ = 1
    rw [← transpose_mul,col,transpose_one]
  apply Complex.ofReal_injective
  rw [form_trace,form_trace]
  change Matrix.trace (Matrix.of (YangOrbit.turn V W) * (Matrix.of (YangOrbit.turn V W))ᴴ) / 2 =
    Matrix.trace (W * Wᴴ) / 2
  rw [turn_matrix,conjTranspose_mul,conjTranspose_mul,← Matrix.mul_assoc,
    Matrix.mul_assoc (V * W),orth,Matrix.mul_one,← Matrix.mul_assoc,Matrix.trace_mul_comm,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,col,Matrix.one_mul]

theorem variable_rotate (w : CPair.Form) (hw : CPair.Alt w)
    (cross : ∀ i j : Purity16.Orb, i.val < 4 → 4 ≤ j.val → w i j = 0) :
    ∃ (U : Orbit16.Matrix10) (d : Fin 5 → ℝ), Unitary16.Unitary U ∧ YangOrbit.turn U w = weighted d ∧
       (∀ i j : Purity16.Orb, U i j ≠ 0 → (i.val < 4 ↔ j.val < 4)) ∧ (∀ i, 0 ≤ d i) ∧
       (∑ i, d i ^ 2) = CPair.wt w ∧ CPair.Alt (weighted d) := by
  let W : Matrix Orb Orb ℂ := Matrix.of w
  let X := W.submatrix splitIndex splitIndex
  let A : Matrix TopRows TopRows ℂ := X.submatrix Sum.inl Sum.inl
  let B : Matrix LowRows LowRows ℂ := X.submatrix Sum.inr Sum.inr
  have skewA : Aᵀ = -A := by ext i j; exact hw _ _
  have skewB : Bᵀ = -B := by ext i j; exact hw _ _
  have sep : X = fromBlocks A 0 0 B := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j => rfl
      | inr j => exact cross _ _ (top_index i) (low_index j)
    | inr i =>
      cases j with
      | inl j =>
        change w (splitIndex (Sum.inr i)) (splitIndex (Sum.inl j)) = 0
        rw [hw,cross _ _ (top_index j) (low_index i),neg_zero]
      | inr j => rfl
  obtain ⟨a,R₁,na,r₁,_,peq⟩ := FullPf.full_normal A skewA
  obtain ⟨b,R₂,nb,r₂,_,qeq⟩ := FullPf.full_normal B skewB
  let d := strengths5 a b
  let P := R₁ᴴ
  let Q := R₂ᴴ
  have punit : Pᴴ * P = 1 := by unfold P; rw [conjTranspose_conjTranspose,Matrix.mul_eq_one_comm.mp r₁]
  have qunit : Qᴴ * Q = 1 := by unfold Q; rw [conjTranspose_conjTranspose,Matrix.mul_eq_one_comm.mp r₂]
  change P * A * Pᵀ = _ at peq
  change Q * B * Qᵀ = _ at qeq
  let V := fromBlocks P 0 0 Q
  have vunit : Vᴴ * V = 1 := by
    simp [V,fromBlocks_conjTranspose,fromBlocks_multiply,punit,qunit,fromBlocks_one]
  have veq : V * X * Vᵀ = (Matrix.of (weighted d)).submatrix splitIndex splitIndex := by
    rw [variable_split,sep]
    simp [V,fromBlocks_transpose,fromBlocks_multiply,peq,qeq]
  let U := V.submatrix splitIndex.symm splitIndex.symm
  have hu : Uᴴ * U = 1 := by
    unfold U
    rw [conjTranspose_submatrix,submatrix_mul_equiv,vunit,submatrix_one_equiv]
  have u : Unitary16.Unitary U := by
    intro i j
    rw [← Matrix.one_apply (α:=ℂ),← hu]
    rfl
  have rd : YangOrbit.turn U w = weighted d := by
    have back : W = X.submatrix splitIndex.symm splitIndex.symm := by
      simp [X,submatrix_submatrix]
    have result : U * W * Uᵀ = Matrix.of (weighted d) := by
      rw [back]
      unfold U
      rw [transpose_submatrix,submatrix_mul_equiv,submatrix_mul_equiv,veq]
      simp [submatrix_submatrix]
    exact Matrix.of.injective ((turn_matrix U W).trans result)
  refine ⟨U,d,u,rd,?_,?_,?_,weighted_alt d⟩
  · intro i j ne
    obtain ⟨a,rfl⟩ := splitIndex.surjective i
    obtain ⟨b,rfl⟩ := splitIndex.surjective j
    change U _ _ ≠ 0 at ne
    simp only [U,submatrix_apply,Equiv.symm_apply_apply] at ne
    rcases a with a|a <;> rcases b with b|b
    · exact iff_of_true (top_index a) (top_index b)
    · exact (ne rfl).elim
    · exact (ne rfl).elim
    · exact iff_of_false (not_lt.mpr (low_index a)) (not_lt.mpr (low_index b))
  · intro i
    fin_cases i
    · exact na 0
    · exact na 1
    · exact nb 0
    · exact nb 1
    · exact nb 2
  · rw [← weighted_weight,← rd,turn_weight U u]

theorem variable_canonical (y : Paper16.Input) (w : CPair.Form) (hw : CPair.Alt w)
    (cross : ∀ i j : Purity16.Orb, i.val < 4 → 4 ≤ j.val → w i j = 0)
    (z : ℂ) (rep : load y = z • make w (make w vac)) :
    ∃ (U : Orbit16.Matrix10) (d : Fin 5 → ℝ), Unitary16.Unitary U ∧ YangOrbit.turn U w = weighted d ∧
       (∀ i j : Purity16.Orb, U i j ≠ 0 → (i.val < 4 ↔ j.val < 4)) ∧ (∀ i, 0 ≤ d i) ∧
       (∑ i, d i ^ 2) = CPair.wt w ∧ CPair.Alt (weighted d) ∧
       load (Cut16.move U y) = z • make (weighted d) (make (weighted d) vac) := by
  obtain ⟨U,d,hu,r,block,nn,total,alt⟩ := variable_rotate w hw cross
  refine ⟨U,d,hu,r,block,nn,total,alt,tensor_inj (load_grade _) (square_grade _ _) ?_⟩
  rw [Cut16.transform,rep,covariant U _ hw z (by rw [r];exact alt),r]

end Orbit89
#check Orbit89.weighted_alt
#print axioms Orbit89.weighted_alt
#check Orbit89.variable_split
#print axioms Orbit89.variable_split
#check Orbit89.weighted_weight
#print axioms Orbit89.weighted_weight
#check Orbit89.form_trace
#print axioms Orbit89.form_trace
#check Orbit89.turn_weight
#print axioms Orbit89.turn_weight
#check Orbit89.variable_rotate
#print axioms Orbit89.variable_rotate
#check Orbit89.variable_canonical
#print axioms Orbit89.variable_canonical
