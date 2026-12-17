import MAATSO10.CAR
noncomputable section
namespace MAAT.Fock

structure Frame where
  up : Axis → Op
  down : Axis → Op
  rel : ∀ i j x, down i (up j x) = (if i = j then x else 0) - up j (down i x)
  ad : ∀ i x y, br (down i x) y = br (up i y) x
  nil : ∀ i j x, down i (down j x) = -down j (down i x)

lemma put_put (i j : Axis) (x : Space) : put i (put j x) = -put j (put i x) := by
  have hh (y : Space) : br (put i (put j x)) y = br (-put j (put i x)) y := by
    rw [coadj,br_flip,coadj,take_take j i,br_neg,br_neg,coadj,br_flip _ (put i x),coadj]
  funext s
  simpa [br,Pi.single_apply] using hh (Pi.single s 1)

def direct : Frame := ⟨put,take,car',adj,take_take⟩
def holes : Frame := ⟨take,put,car,coadj,put_put⟩

namespace Frame
variable (f : Frame)
def level (n : ℕ) (x : Space) : Prop := ∑ i, f.up i (f.down i x) = (n:ℝ) • x

lemma mass {n : ℕ} {x : Space} (h : f.level n x) (y : Space) :
    (∑ i, br (f.down i x) (f.down i y)) = (n:ℝ) * br x y := by
  rw [← br_smul,← h,br_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [br_flip,f.ad]

lemma energy {n : ℕ} {x : Space} (h : f.level n x) :
    (∑ i, en (f.down i x)) = (n:ℝ) * en x := f.mass h x

lemma lower {n : ℕ} {x : Space} (h : f.level (n+1) x) (j : Axis) :
    f.level n (f.down j x) := by
  have e := congrArg (f.down j) h
  simp only [map_sum,map_add,map_smul,f.rel,f.nil j, map_neg,sub_neg_eq_add,Finset.sum_add_distrib,
    Finset.sum_ite_eq,Finset.mem_univ,if_true,Nat.cast_add,Nat.cast_one,add_smul,one_smul] at e
  unfold level
  rw [add_comm] at e
  exact add_right_cancel e

def build (n : ℕ) (A : Axis → Space) : Space :=
  ((n:ℝ)+1)⁻¹ • ∑ i, f.up i (A i)

lemma unpack {n : ℕ} {A : Axis → Space} (hl : ∀ i, f.level n (A i))
    (ha : ∀ i j, f.down i (A j) = -f.down j (A i)) (j : Axis) :
    f.down j (f.build n A) = A j := by
  have he (i : Axis) : f.down j (f.up i (A i)) =
      (if j = i then A i else 0) + f.up i (f.down i (A j)) := by
    rw [f.rel,ha j i,map_neg,sub_neg_eq_add]
  simp only [build,map_smul,map_sum,he,Finset.sum_add_distrib,Finset.sum_ite_eq,
    Finset.mem_univ,if_true]
  rw [hl j]
  have h : A j + (n:ℝ) • A j = ((n:ℝ)+1) • A j := by rw [add_smul,one_smul,add_comm]
  rw [h,inv_smul_smul₀ (by positivity)]

lemma level_build {n : ℕ} {A : Axis → Space} (he : ∀ i, f.down i (f.build n A) = A i) :
    f.level (n+1) (f.build n A) := by
  unfold level
  simp only [he]
  rw [Nat.cast_add,Nat.cast_one,build,smul_inv_smul₀ (by positivity)]

lemma recover {n : ℕ} {x : Space} (hl : f.level (n+1) x) :
    f.build n (fun i => f.down i x) = x := by
  unfold build
  rw [hl,Nat.cast_add,Nat.cast_one,inv_smul_smul₀ (by positivity)]

lemma build_neg (n : ℕ) (A : Axis → Space) :
    f.build n (fun i => -A i) = -f.build n A := by
  simp [build]
end Frame

def empty : Space := Pi.single ∅ 1
def full : Space := Pi.single Finset.univ 1

lemma put_full (i : Axis) : put i full = 0 := by
  funext s
  have h : s.erase i ≠ Finset.univ := by
    intro he
    have hh := Finset.notMem_erase i s
    rw [he] at hh
    simp at hh
  simp [put_at,full,h]
lemma take_empty (i : Axis) : take i empty = 0 := by
  funext s; simp [take_at,empty]
lemma vacuum (r : ℝ) : direct.level 0 (r • empty) := by
  simp [Frame.level,direct,take_empty]
lemma top (r : ℝ) : holes.level 0 (r • full) := by
  simp [Frame.level,holes,put_full]

lemma br_empty (a b : ℝ) : br (a • empty) (b • empty) = a*b := by
  simp [br,empty,Pi.single_apply]
lemma br_full (a b : ℝ) : br (a • full) (b • full) = a*b := by
  simp [br,full,Pi.single_apply]

lemma occupation (x : Space) (s : Face) :
    (∑ i, put i (take i x) s) = (s.card:ℝ)*x s := by
  simp only [put_take_at,← Finset.sum_filter]
  simp

lemma duality {n m : ℕ} {x : Space} (hl : direct.level n x) (hn : n+m = 10) :
    holes.level m x := by
  change ∑ i, take i (put i x) = _
  have hx : ∑ i, put i (take i x) = (n:ℝ) • x := hl
  simp only [car',if_true,Finset.sum_sub_distrib,hx,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,Axis]
  rw [← Nat.cast_smul_eq_nsmul ℝ,← sub_smul]
  congr 1
  push_cast
  have : (n:ℝ)+m = 10 := by exact_mod_cast hn
  linarith

lemma level_top {x : Space} (h : holes.level 0 x) : x = x Finset.univ • full := by
  funext s
  by_cases hs : s = Finset.univ
  · simp [hs,full]
  have hlt : s.card < 10 := by
    simpa [Axis] using Finset.card_lt_card (show s ⊂ Finset.univ from ⟨Finset.subset_univ _,fun h => hs (Finset.Subset.antisymm (Finset.subset_univ _) h)⟩)
  change ∑ i, take i (put i x) = (↑(0:ℕ):ℝ) • x at h
  have he := congrFun h s
  simp only [Finset.sum_apply,car',if_true,Pi.sub_apply,Finset.sum_sub_distrib,
    occupation,Finset.sum_const,Finset.card_univ,Axis,Fintype.card_fin,Nat.cast_zero,
    zero_smul,Pi.zero_apply,nsmul_eq_mul] at he
  simp [full,hs]
  have hh : (s.card : ℝ) < 10 := by exact_mod_cast hlt
  apply mul_left_cancel₀ (sub_ne_zero.mpr hh.ne')
  rw [mul_zero,sub_mul]
  simpa using he

end MAAT.Fock
