import MAATSO10.Four

/-! Exterior algebra in orthonormal subset coordinates. -/
noncomputable section
namespace MAAT.Fock
abbrev Face := Finset Axis
abbrev Space := Face → ℝ
abbrev Op := Space →ₗ[ℝ] Space

def sg (i : Axis) (s : Face) : ℝ := ∏ j ∈ s, if j < i then (-1:ℝ) else 1

lemma sg_sq (i : Axis) (s : Face) : sg i s * sg i s = 1 := by
  rw [sg,← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro j _
  split <;> norm_num

lemma sg_insert (i j : Axis) (s : Face) (h : j ∉ s) :
    sg i (insert j s) = (if j < i then -1 else 1) * sg i s :=
  Finset.prod_insert h

@[simp] lemma sg_self (i : Axis) (s : Face) : sg i (insert i s) = sg i s := by
  by_cases h : i ∈ s
  · rw [Finset.insert_eq_of_mem h]
  · simp [sg_insert i i s h]

@[simp] lemma sg_erase (i : Axis) (s : Face) : sg i (s.erase i) = sg i s := by
  by_cases h : i ∈ s
  · rw [← sg_self,Finset.insert_erase h]
  · rw [Finset.erase_eq_of_notMem h]

def put (i : Axis) : Op where
  toFun x s := if i ∈ s then sg i s * x (s.erase i) else 0
  map_add' x y := by ext s; simp [mul_add]; split <;> simp
  map_smul' c x := by ext s; simp; split <;> ring

def take (i : Axis) : Op where
  toFun x s := if i ∈ s then 0 else sg i s * x (insert i s)
  map_add' x y := by ext s; simp [mul_add]; split <;> simp
  map_smul' c x := by ext s; simp; split <;> ring

lemma put_at (i : Axis) (x : Space) (s : Face) :
    put i x s = if i ∈ s then sg i s * x (s.erase i) else 0 := rfl
lemma take_at (i : Axis) (x : Space) (s : Face) :
    take i x s = if i ∈ s then 0 else sg i s * x (insert i s) := rfl

lemma put_take_at (i : Axis) (x : Space) (s : Face) :
    put i (take i x) s = if i ∈ s then x s else 0 := by
  by_cases h : i ∈ s <;> simp [h,put_at,take_at,Finset.insert_erase,← mul_assoc,sg_sq]

lemma take_put_at (i : Axis) (x : Space) (s : Face) :
    take i (put i x) s = if i ∈ s then 0 else x s := by
  by_cases h : i ∈ s <;> simp [h,put_at,take_at,← mul_assoc,sg_sq]

lemma take_take (i j : Axis) (x : Space) : take i (take j x) = -take j (take i x) := by
  funext s
  by_cases hi : i ∈ s
  · simp [take_at,hi]
  by_cases hj : j ∈ s
  · simp [take_at,hj]
  rcases lt_trichotomy i j with h|rfl|h
  · simp [take_at,hi,hj,h.ne,h.ne',sg_insert _ _ _ hi,sg_insert _ _ _ hj,
      h,not_lt.mpr h.le,Finset.insert_comm]; ring
  · simp [take_at,hi]
  · simp [take_at,hi,hj,h.ne,h.ne',sg_insert _ _ _ hi,sg_insert _ _ _ hj,
      h,not_lt.mpr h.le,Finset.insert_comm]; ring

lemma car (i j : Axis) (x : Space) :
    put i (take j x) = (if i = j then x else 0) - take j (put i x) := by
  funext s
  by_cases h : i = j
  · subst j
    rw [put_take_at,Pi.sub_apply,take_put_at,if_pos rfl]; split <;> simp
  rw [if_neg h,zero_sub]
  by_cases hi : i ∈ s
  · by_cases hj : j ∈ s
    · simp [put_at,take_at,hi,hj,Ne.symm h]
    have hsj := sg_insert j i (s.erase i) (Finset.notMem_erase i s)
    rw [Finset.insert_erase hi] at hsj
    simp only [Pi.neg_apply,put_at,take_at,Finset.mem_erase,
      h,Finset.mem_insert,hi,hj,Finset.erase_insert_of_ne (Ne.symm h),sg_insert i j s hj,
      or_true,if_true,and_false,if_false]
    rw [hsj]
    rcases lt_or_gt_of_ne h with l|l <;> simp [l,not_lt.mpr l.le] <;> ring
  · simp [put_at,take_at,h,hi]

lemma car' (i j : Axis) (x : Space) :
    take i (put j x) = (if i = j then x else 0) - put j (take i x) := by
  rw [car]; simp only [eq_comm (a := j) (b := i),sub_sub_cancel]

def br (x y : Space) := ∑ s, x s * y s
def en (x : Space) := br x x
lemma br_flip (x y : Space) : br x y = br y x := by simp [br,mul_comm]
lemma br_sum {ι : Type} [Fintype ι] (f : ι → Space) (y : Space) :
    br (∑ i, f i) y = ∑ i, br (f i) y := by
  simp only [br,Finset.sum_apply,Finset.sum_mul]; rw [Finset.sum_comm]
lemma br_smul (c : ℝ) (x y : Space) : br (c • x) y = c * br x y := by
  simp [br,Finset.mul_sum,mul_assoc]
lemma br_sub (x y z : Space) : br (x-y) z = br x z - br y z := by
  simp [br,sub_mul,Finset.sum_sub_distrib]
lemma br_add (x y z : Space) : br (x+y) z = br x z + br y z := by
  simp [br,add_mul,Finset.sum_add_distrib]
lemma br_neg (x y : Space) : br (-x) y = -br x y := by simp [br]
@[simp] lemma br_zero (y : Space) : br 0 y = 0 := by simp [br]
lemma en_pos (x : Space) : 0 ≤ en x := by unfold en br; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
lemma br_cs (x y : Space) : br x y ^ 2 ≤ en x * en y := by
  simpa only [br,en,pow_two] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y

lemma adj (i : Axis) (x y : Space) : br (take i x) y = br (put i y) x := by
  let e : Face ≃ Face :=
    ⟨fun s => if i ∈ s then s.erase i else insert i s,
      fun s => if i ∈ s then s.erase i else insert i s,
      fun s => by by_cases h : i ∈ s <;> simp [h,Finset.insert_erase],
      fun s => by by_cases h : i ∈ s <;> simp [h,Finset.insert_erase]⟩
  unfold br
  conv_rhs => rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : i ∈ s <;> simp [e,h,take_at,put_at]
  ring

lemma coadj (i : Axis) (x y : Space) : br (put i x) y = br (take i y) x := (adj _ _ _).symm

lemma pyth (i : Axis) (x : Space) : en (put i x) + en (take i x) = en x := by
  unfold en
  rw [adj,car,if_pos rfl,br_sub,← coadj i x (put i x)]
  ring
end MAAT.Fock
