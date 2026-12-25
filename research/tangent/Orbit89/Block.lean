import Global.Youla
import Mathlib.Data.Matrix.Block

/- The two skew restrictions are brought to the same positive normal form
without mixing the two natural occupation eigenspaces. -/
noncomputable section
namespace Orbit89
open Matrix Purity16 CPair YangOrbit
open scoped ComplexConjugate
set_option maxHeartbeats 3200000

abbrev TopRows := FullPf.Rows 2
abbrev LowRows := FullPf.Rows 3

def splitIndex : TopRows ⊕ LowRows ≃ Orb where
  toFun := Sum.elim
    (fun p => ⟨2 * p.1.val + (if p.2 then 1 else 0),by split <;> omega⟩)
    (fun p => ⟨4 + 2 * p.1.val + (if p.2 then 1 else 0),by split <;> omega⟩)
  invFun := fun i => if h : i.val < 4 then
    Sum.inl (⟨i.val / 2,by omega⟩,decide (i.val % 2 = 1))
    else Sum.inr (⟨(i.val - 4) / 2,by omega⟩,decide (i.val % 2 = 1))
  left_inv := by
    rintro (⟨i,b⟩|⟨i,b⟩) <;> fin_cases i <;> cases b <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

theorem top_index : ∀ i : TopRows, (splitIndex (Sum.inl i)).val < 4 := by decide +kernel
theorem low_index : ∀ i : LowRows, 4 ≤ (splitIndex (Sum.inr i)).val := by decide +kernel

abbrev standardBlock (m : ℕ) := FullPf.blocks (K:=ℂ) (fun _ : Fin m => 3/5)

theorem split_standard :
    (Matrix.of std).submatrix splitIndex splitIndex =
    fromBlocks (standardBlock 2) 0 0 (standardBlock 3) := by
  have labL : ∀ i j : TopRows, (splitIndex (Sum.inl i), splitIndex (Sum.inl j)) ∈ edges ↔
      i.1 = j.1 ∧ i.2 = false ∧ j.2 = true := by decide +kernel
  have labR : ∀ i j : LowRows, (splitIndex (Sum.inr i), splitIndex (Sum.inr j)) ∈ edges ↔
      i.1 = j.1 ∧ i.2 = false ∧ j.2 = true := by decide +kernel
  have negL : ∀ i j, (splitIndex (Sum.inl i), splitIndex (Sum.inr j)) ∉ edges := by decide +kernel
  have negR : ∀ i j, (splitIndex (Sum.inr i), splitIndex (Sum.inl j)) ∉ edges := by decide +kernel
  ext i j
  rcases i with ⟨i,b⟩|⟨i,b⟩ <;> rcases j with ⟨j,c⟩|⟨j,c⟩
  · rw [submatrix_apply,of_apply,std,fromBlocks_apply₁₁,standardBlock,FullPf.block_entry]
    cases b <;> cases c <;> simp [labL,eq_comm,neg_div]
  · simp [std,negL,negR]
  · simp [std,negL,negR]
  · rw [submatrix_apply,of_apply,std,fromBlocks_apply₂₂,standardBlock,FullPf.block_entry]
    cases b <;> cases c <;> simp [labR,eq_comm,neg_div]

/-- FullPf.full_normal with the strengths fixed by the common Gram matrix. -/
theorem restriction_normal {r : ℕ} (A : Matrix (FullPf.Rows r) (FullPf.Rows r) ℂ)
    (skew : Aᵀ = -A)
    (gram : A * Aᴴ = (9/25 : ℂ) • (1 : Matrix (FullPf.Rows r) (FullPf.Rows r) ℂ)) :
    ∃ U : Matrix (FullPf.Rows r) (FullPf.Rows r) ℂ,
      Uᴴ * U = 1 ∧ U * A * Uᵀ = standardBlock r := by
  obtain ⟨d,V,nd,unit,_,eq⟩ := FullPf.full_normal A skew
  have orth : Vᴴᵀ * (Vᴴᵀ)ᴴ = 1 := by
    rw [show (Vᴴᵀ)ᴴ = Vᵀ from by change (Vᴴᴴ)ᵀ = Vᵀ; rw [conjTranspose_conjTranspose],
      ← transpose_mul,Matrix.mul_eq_one_comm.mp unit,transpose_one]
  have diag := FullPf.block_sq (K:=ℂ) d
  rw [← eq,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    ← Matrix.mul_assoc,Matrix.mul_assoc (Vᴴ * A),orth,Matrix.mul_one,
    ← Matrix.mul_assoc,Matrix.mul_assoc Vᴴ A,gram,Matrix.mul_smul,Matrix.mul_one,
    Matrix.smul_mul,unit] at diag
  have ds : d = fun _ => 3/5 := by
    funext i
    have at_i := congrArg (fun M => M (i,false) (i,false)) diag
    simp at at_i
    have r' : 9/25 = d i ^ 2 := by apply Complex.ofReal_injective; push_cast; exact at_i
    nlinarith only [r',nd i]
  rw [ds] at eq
  exact ⟨Vᴴ,by rw [conjTranspose_conjTranspose,Matrix.mul_eq_one_comm.mp unit],eq⟩

theorem block_rotate (w : CPair.Form) (hw : CPair.Alt w)
    (norm : ∀ i j, ∑ k, w i k * conj (w j k) = if i=j then (9:ℂ)/25 else 0)
    (cross : ∀ i j : Purity16.Orb, i.val < 4 → 4 ≤ j.val → w i j = 0) :
    ∃ U : Orbit16.Matrix10, Unitary16.Unitary U ∧ YangOrbit.turn U w = YangOrbit.std ∧
       ∀ i j : Purity16.Orb, U i j ≠ 0 → (i.val < 4 ↔ j.val < 4) := by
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
  have gram : W * Wᴴ = (9/25 : ℂ) • (1 : Matrix Orb Orb ℂ) := by
    ext i j
    rw [Matrix.mul_apply,smul_apply,Matrix.one_apply]
    simpa [W,smul_eq_mul] using norm i j
  have ga : X * Xᴴ = (9/25 : ℂ) • (1 : Matrix (TopRows ⊕ LowRows) (TopRows ⊕ LowRows) ℂ) := by
    unfold X
    rw [conjTranspose_submatrix,submatrix_mul_equiv,gram]
    change (9/25 : ℂ) • ((1 : Matrix Orb Orb ℂ).submatrix splitIndex splitIndex) = _
    rw [submatrix_one_equiv]
  rw [sep,fromBlocks_conjTranspose,fromBlocks_multiply,← fromBlocks_one,fromBlocks_smul] at ga
  obtain ⟨eqA,_,_,eqB⟩ := fromBlocks_inj.mp ga
  obtain ⟨P,punit,peq⟩ := restriction_normal A skewA (by simpa using eqA)
  obtain ⟨Q,qunit,qeq⟩ := restriction_normal B skewB (by simpa using eqB)
  let V := fromBlocks P 0 0 Q
  have vunit : Vᴴ * V = 1 := by
    simp [V,fromBlocks_conjTranspose,fromBlocks_multiply,punit,qunit,fromBlocks_one]
  have veq : V * X * Vᵀ = (Matrix.of std).submatrix splitIndex splitIndex := by
    rw [split_standard,sep]
    simp [V,fromBlocks_transpose,fromBlocks_multiply,peq,qeq]
  let U := V.submatrix splitIndex.symm splitIndex.symm
  have hu : Uᴴ * U = 1 := by
    unfold U
    rw [conjTranspose_submatrix,submatrix_mul_equiv,vunit,submatrix_one_equiv]
  refine ⟨U,?_,?_,?_⟩
  · intro i j
    rw [← Matrix.one_apply (α:=ℂ),← hu]
    rfl
  · have back : W = X.submatrix splitIndex.symm splitIndex.symm := by
      simp [X,submatrix_submatrix]
    have result : U * W * Uᵀ = Matrix.of std := by
      rw [back]
      unfold U
      rw [transpose_submatrix,submatrix_mul_equiv,submatrix_mul_equiv,veq]
      simp [submatrix_submatrix]
    exact Matrix.of.injective ((turn_matrix U W).trans result)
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

end Orbit89
#check Orbit89.top_index
#print axioms Orbit89.top_index
#check Orbit89.low_index
#print axioms Orbit89.low_index
#check Orbit89.split_standard
#print axioms Orbit89.split_standard
#check Orbit89.restriction_normal
#print axioms Orbit89.restriction_normal
#check Orbit89.block_rotate
#print axioms Orbit89.block_rotate
