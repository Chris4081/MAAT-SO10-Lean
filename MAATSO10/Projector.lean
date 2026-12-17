import MAATSO10.Local
import MAATSO10.Estimate
noncomputable section
namespace MAAT
open Matrix
open scoped Matrix

def inside (i : Axis) := i.val < 4
instance (i : Axis) : Decidable (inside i) := inferInstanceAs (Decidable (i.val < 4))
def core (i : PairIx) := inside i.1 ∧ inside i.2
instance (i : PairIx) : Decidable (core i) := inferInstanceAs (Decidable (inside i.1 ∧ inside i.2))
def A0 := op unitBlade
def restrictRows (M : Mat) : Mat := Matrix.of fun i j => if core i then M i j else 0
def weight2 (Y : Four) := sqNorm (restrictRows (op Y))

def unitSqCheck (i j : PairIx) : ℤ :=
  if core i then 2*((if i=j then 1 else 0)-(if i.swap=j then 1 else 0)) else 0
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
theorem test_projector : test (fun i j =>
    dotRow (unitRows i) (qZ simpleCoeff j) == unitSqCheck i j) = true := by decide +kernel

theorem projector_entry (i j : PairIx) : (A0*A0) i j =
    if core i then 2*((if i=j then 1 else 0)-(if i.swap=j then 1 else 0)) else 0 := by
  have he : dotRow (unitRows i) (qZ simpleCoeff j) = unitSqCheck i j :=
    eq_of_beq (test_ok test_projector i j)
  rw [A0,op_sq,unitBlade,gram_cast,gram_ok unitRows_valid,he]
  simp [unitSqCheck,apply_ite Int.cast]

theorem projector_apply (Y : Four) :
    A0*A0*op Y = (4:ℝ) • restrictRows (op Y) := by
  ext i j
  rw [Matrix.mul_apply,Matrix.smul_apply]
  have hf : op Y i.swap j = -op Y i j := flip₁ _ _ _ _ _
  by_cases h : core i
  · simp only [projector_entry,h,if_true,restrictRows,Matrix.of_apply]
    simp [mul_assoc,← Finset.mul_sum,sub_mul,ite_mul,hf,smul_eq_mul]
    ring
  · simp [projector_entry,h,restrictRows]

lemma A0_support (i j : PairIx) (h : ¬ core i) : A0 i j = 0 := by
  have hh := projector_entry i i
  rw [if_neg h] at hh
  unfold A0 at hh
  rw [op_sq] at hh
  simp only [gram,← pow_two] at hh
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => sq_nonneg _)).mp hh j (Finset.mem_univ _))

lemma A0_restrict (M : Mat) : A0 * restrictRows M = A0 * M := by
  ext i j
  simp only [Matrix.mul_apply,restrictRows, Matrix.of_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs with h
  · rfl
  · have he : A0 i k = 0 := (op_sym unitBlade i k).trans (A0_support _ _ h)
    rw [he,zero_mul,zero_mul]

lemma op_zero_core {Z : Four} (hz : Z first = 0) {i j : PairIx} (hi : core i) (hj : core j) :
    op Z i j = 0 := by
  have mem (a : Axis) (ha : inside a) : a ∈ first.val := by
    change a ∈ ({0,1,2,3} : Finset Axis)
    unfold inside at ha
    fin_cases a <;> first | decide | contradiction
  simp only [op,Matrix.of_apply,Q,e,pick]
  split_ifs with hh
  · have h' : (⟨{i.1,i.2,j.1,j.2},hh⟩ : Blade) = first := by
      apply Subtype.ext
      apply Finset.eq_of_subset_of_card_le _ (by rw [first.property]; exact hh.ge)
      intro a ha
      simp only [Finset.mem_insert,Finset.mem_singleton] at ha
      rcases ha with rfl|rfl|rfl|rfl
      · exact mem _ hi.1
      · exact mem _ hi.2
      · exact mem _ hj.1
      · exact mem _ hj.2
    rw [h',hz,mul_zero]
  · ring

theorem sandwich {Z : Four} (hz : Z first = 0) : A0 * op Z * A0 = 0 := by
  ext i j
  simp only [Matrix.mul_apply,Finset.sum_mul,Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
  by_cases hk : core k
  · by_cases hl : core l
    · rw [op_zero_core hz hl hk]; ring
    · have he : A0 i l = 0 := (op_sym unitBlade i l).trans (A0_support _ _ hl)
      rw [he]; ring
  · rw [A0_support _ _ hk]; ring
end MAAT
