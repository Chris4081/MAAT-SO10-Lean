import MAATSO10.Frame
noncomputable section
namespace MAAT.Fock
abbrev Coeff := Axis → Axis → ℝ
def skew (w : Coeff) := ∀ i j, w i j = -w j i
def norm2 (w : Coeff) := (∑ i, ∑ j, (w i j)^2) / 2
def rowTake (w : Coeff) (i : Axis) (x : Space) := ∑ j, w i j • take j x
def rowPut (w : Coeff) (i : Axis) (x : Space) := ∑ j, w i j • put j x
def make (w : Coeff) (x : Space) := (2:ℝ)⁻¹ • ∑ i, take i (rowTake w i x)
def kill (w : Coeff) (x : Space) := (2:ℝ)⁻¹ • ∑ i, rowPut w i (put i x)
variable {w : Coeff}

lemma row_adj (w : Coeff) (i : Axis) (x y : Space) :
    br (rowTake w i x) y = br (rowPut w i y) x := by
  simp only [rowTake,rowPut,br_sum,br_smul,adj]

lemma dual_pair (w : Coeff) (x y : Space) : br (make w x) y = br (kill w y) x := by
  simp only [make,kill,br_smul,br_sum,adj]
  simp_rw [br_flip (put _ _) (rowTake _ _ _),row_adj]

lemma row_rel (w : Coeff) (i j : Axis) (x : Space) :
    put i (rowTake w j x) = w j i • x - rowTake w j (put i x) := by
  simp only [rowTake,map_sum,map_smul,car,smul_sub,Finset.sum_sub_distrib,
    smul_ite,smul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true]

lemma row_pyth (w : Coeff) (i : Axis) (x : Space) :
    en (rowTake w i x) + en (rowPut w i x) = (∑ j, (w i j)^2) * en x := by
  have he : rowPut w i (rowTake w i x) =
      (∑ j, (w i j)^2) • x - rowTake w i (rowPut w i x) := by
    conv_lhs => unfold rowPut
    simp only [row_rel,smul_sub,Finset.sum_sub_distrib,smul_smul,pow_two,Finset.sum_smul]
    congr 1
    simp only [rowTake,rowPut,map_sum,map_smul,Finset.smul_sum,smul_smul]
    rw [Finset.sum_comm]
    simp only [mul_comm]
  unfold en
  rw [row_adj,he,br_sub,br_smul,row_adj]
  ring

lemma put_make (hw : skew w) (i : Axis) (x : Space) :
    put i (make w x) = make w (put i x) + rowTake w i x := by
  have hx (j : Axis) : put i (take j (rowTake w j x)) =
      (if i = j then rowTake w j x else 0) +
      (w i j • take j x + take j (rowTake w j (put i x))) := by
    rw [car,row_rel,hw j i,map_sub,map_smul,neg_smul]; abel
  unfold make
  simp only [map_smul,map_sum,hx,Finset.sum_add_distrib,Finset.sum_ite_eq,
    Finset.mem_univ,if_true]
  change (2:ℝ)⁻¹ • (rowTake w i x + (rowTake w i x + _)) = _
  module

lemma take_make (w : Coeff) (i : Axis) (x : Space) :
    take i (make w x) = make w (take i x) := by
  have hh (j k : Axis) : take i (take j (take k x)) = take j (take k (take i x)) := by
    rw [take_take i j,take_take i k,map_neg,neg_neg]
  simp only [make,rowTake,map_sum,map_smul,hh]

lemma commutator (hw : skew w) (x : Space) :
    en (make w x) + ∑ i, en (rowPut w i x) = en (kill w x) + norm2 w * en x := by
  have aux (i : Axis) :
      br (rowTake w i x) (make w (put i x)) =
      br (rowPut w i (put i x)) (kill w x) +
        ∑ j, w i j * br (rowTake w j (put i x)) x := by
    conv_lhs => unfold rowTake
    conv_rhs => lhs; unfold rowPut
    rw [br_sum,br_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [br_smul,br_smul,adj,put_make hw,br_add,dual_pair,br_flip (kill w x),mul_add]
  have neg : (∑ i, ∑ j, w i j * br (rowTake w j (put i x)) x) =
      -∑ j, en (rowPut w j x) := by
    rw [Finset.sum_comm,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_rhs => unfold en; arg 1; lhs; unfold rowPut
    rw [br_sum,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [br_smul,hw i j,row_adj,br_flip (rowPut w j x),neg_mul]
  have hh : en (make w x) = (2:ℝ)⁻¹ *
      (∑ i, (br (rowTake w i x) (make w (put i x)) + en (rowTake w i x))) := by
    unfold en
    conv_lhs => lhs; unfold make
    rw [br_smul,br_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [adj,put_make hw,br_add,br_flip (make w _)]
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => aux i)
  rw [Finset.sum_add_distrib,neg,← br_sum] at he
  have h₁ : br (∑ i, rowPut w i (put i x)) (kill w x) = 2 * en (kill w x) := by
    unfold en
    conv_rhs => arg 2; lhs; unfold kill
    rw [br_smul]; ring
  rw [h₁] at he
  have h₂ := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => row_pyth w i x)
  rw [Finset.sum_add_distrib,← Finset.sum_mul] at h₂
  rw [Finset.sum_add_distrib,he] at hh
  unfold norm2
  linarith only [hh,h₂]
end MAAT.Fock
