import Orbit89.Base

/- The rescaling of the fully occupied leading block commutes with the
   4+6 subgroup. Use all ordered tensor indices, including repetitions. -/
noncomputable section
namespace Orbit89
open Finset Purity16 Fock16 DeletionFock16 Orbit16 Paper16
open scoped ComplexConjugate Matrix
set_option maxHeartbeats 3200000

theorem top_slots (v : Four) (hv : (supp v).card = 4) :
    miss first (supp v) = 0 ↔ ∀ i, (v i).val < 4 := by
  let t := univ.map first
  have ct : t.card = 4 := by simp [t]
  have lt (i : Orb) : i ∈ t ↔ i.val < 4 := by
    change i ∈ univ.map first ↔ i.val < 4
    fin_cases i <;> decide
  have eq : miss first (supp v) = 0 ↔ t ⊆ supp v := by
    rw [miss,card_eq_zero,filter_eq_empty_iff]
    constructor
    · intro h j hj
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hj
      exact not_not.mp (h hi)
    · intro h i hi
      exact not_not.mpr (h (mem_map.mpr ⟨i,hi,rfl⟩))
  rw [eq]
  constructor
  · intro sub i
    rw [← lt,eq_of_subset_of_card_le sub (by rw [ct,hv])]
    exact mem_image_of_mem v (mem_univ i)
  · intro h
    have sub : supp v ⊆ t := by
      intro i hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      exact (lt _).mpr (h j)
    rw [eq_of_subset_of_card_le sub (by rw [hv,ct])]

def slotWeight (v : Four) : ℂ := if ∀ i, (v i).val < 4 then 1/3 else 1

theorem tensor_shrink {x : Space} (hx : grade 4 x) (v : Four) :
    tensor (shrink x) v = slotWeight v * tensor x v := by
  rw [tensor,tensor,shrink_apply]
  by_cases hv : (supp v).card = 4
  · simp only [top_slots v hv,slotWeight]
    split <;> ring
  · simp [hx _ hv]

theorem move_shrink (U : Matrix10) (_hu : Unitary16.Unitary U)
    (blocks : ∀ i j : Orb, U i j ≠ 0 → (i.val < 4 ↔ j.val < 4))
    (x y : Input) (e : load y = shrink (load x)) :
    load (Cut16.move U y) = shrink (load (Cut16.move U x)) := by
  apply YangOrbit.tensor_inj (load_grade _) (shrink_grade (load_grade _))
  funext v
  rw [tensor_shrink (load_grade _),Cut16.transform,Cut16.transform,e,
    Unitary16.act,Unitary16.act,mul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [tensor_shrink (load_grade _)]
  by_cases h : (∏ i, U (v i) (w i)) = 0
  · rw [h,zero_mul,zero_mul,mul_zero]
  have agree (i : I) := blocks (v i) (w i) (fun he => h (prod_eq_zero (mem_univ i) he))
  have eq : slotWeight v = slotWeight w := by simp only [slotWeight,agree]
  rw [eq,mul_left_comm]

def comp (U V : Matrix10) : Matrix10 := Matrix.of U * Matrix.of V

theorem comp_unitary (U V : Matrix10) (hu : Unitary16.Unitary U)
    (hv : Unitary16.Unitary V) : Unitary16.Unitary (comp U V) := by
  have conv (A : Matrix10) : Unitary16.Unitary A ↔
      (Matrix.of A)ᴴ * Matrix.of A = 1 := by
    constructor
    · intro h
      ext i j
      rw [Matrix.one_apply]
      exact h i j
    · intro h i j
      rw [← Matrix.one_apply (α:=ℂ), ← h]
      rfl
  rw [conv] at hu hv ⊢
  change (Matrix.of U * Matrix.of V)ᴴ * (Matrix.of U * Matrix.of V) = 1
  rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (Matrix.of U)ᴴ,
    hu,Matrix.one_mul,hv]

theorem move_comp (U V : Matrix10) (x : Input) :
    Cut16.move (comp U V) x = Cut16.move U (Cut16.move V x) := by
  rw [Cut16.move,Cut16.move,Cut16.transform]
  apply congrArg compress
  funext v
  simp only [Unitary16.act,comp,Matrix.mul_apply,Matrix.of_apply]
  have p (w : Four) := Fintype.prod_sum (κ:=fun _ : I => Orb)
    (fun i k => U (v i) k * V k (w i))
  simp_rw [p]
  simp only [sum_mul,prod_mul_distrib]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => by rw [mul_sum];simp only [mul_assoc]

theorem load_smul (a : ℂ) (x : Input) : load (a • x) = a • load x := by
  ext s : 1
  by_cases h : s.card = 4
  · rw [PiLp.smul_apply,load_at _ ⟨s,h⟩,load_at _ ⟨s,h⟩]; rfl
  · rw [PiLp.smul_apply,load_grade _ _ h,load_grade _ _ h,smul_zero]

theorem move_smul (U : Matrix10) (a : ℂ) (x : Input) :
    load (Cut16.move U (a • x)) = a • load (Cut16.move U x) := by
  apply YangOrbit.tensor_inj (load_grade _) (by
    intro s h
    rw [PiLp.smul_apply,load_grade _ _ h,smul_zero])
  have scale (X : Space) (v : Four) : tensor (a • X) v = a * tensor X v := by
    rw [tensor,tensor,PiLp.smul_apply,smul_eq_mul];ring
  funext v
  rw [scale,Cut16.transform,Cut16.transform,load_smul,Unitary16.act,Unitary16.act,mul_sum]
  exact sum_congr rfl fun w _ => by rw [scale,mul_left_comm]

#print axioms top_slots
#print axioms tensor_shrink
#print axioms move_shrink
#print axioms comp_unitary
#print axioms move_comp
#print axioms load_smul
#print axioms move_smul
end Orbit89
