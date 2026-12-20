import Coupled.Mixed
noncomputable section
namespace MAAT.Fock.Cap.AB
open MAAT.Cone MAAT.Heavy MAAT.Fock.Tail MAAT.Fock.Cut MAAT.Fock.Rigidity MAAT.Fermion
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

lemma controlled {v : Coeff} (hv : skew v) (cv : cross v) (x : Space) (y : Axis → Space) (outer : Bool) :
    (∑ i, if decide (i.val<6) = outer then br (rowPut v i x) (y i) else 0)^2 ≤
      norm2 v * en x * (∑ i, if decide (i.val<6) = outer then en (y i) else 0) := by
  let test (i : Axis) := decide (i.val<6) = outer
  have n : (∑ i, if test i then ∑ j, (v i j)^2 else 0) = norm2 v := by
    have a := outer_norm hv cv
    cases outer
    · simp [test]
      have m (i : Axis) : (if 6 ≤ i.val then ∑ j, (v i j)^2 else 0) =
          (∑ j, (v i j)^2) - (if i.val<6 then ∑ j, (v i j)^2 else 0) := by
        split_ifs <;> first | omega | ring
      simp only [m,Finset.sum_sub_distrib,a,norm2]
      ring
    · simpa [test] using a
  have bd : (∑ i, if test i then en (rowPut v i x) else 0) ≤ norm2 v * en x := by
    rw [← n,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    split
    · linarith only [row_pyth v i x,en_pos (rowTake v i x)]
    · simp
  have c := sum_cs (fun i => if test i then rowPut v i x else 0) (fun i => if test i then y i else 0)
  have f (i : Axis) (u z : Space) : br (if test i then u else 0) (if test i then z else 0) =
      if test i then br u z else 0 := by split <;> simp
  simp only [en,f] at c
  exact c.trans (mul_le_mul_of_nonneg_right bd (Finset.sum_nonneg fun i _ =>
    ite_nonneg (en_pos _) le_rfl))

lemma inner_pair {v : Coeff} (hv : skew v) (cv : cross v) (x y : Space) :
    br (make v x) y = -(∑ i : Axis, if 6 ≤ i.val then br (rowPut v i y) (take i x) else 0) := by
  have s (i : Axis) : br (rowTake v i x) (put i y) = -br (rowPut v i y) (take i x) := by
    simp only [rowTake,rowPut,br_sum,br_smul,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [adj,put_put j i,br_neg,← adj,br_flip (take i x),mul_neg]
  have a : 2*br (make v x) y = ∑ i, br (rowTake v i x) (put i y) := by
    simp only [make,br_smul,br_sum,adj,br_flip (put _ _) (rowTake _ _ _)]
    ring
  have b := outer_pair hv cv x y
  have q (i : Axis) : br (rowTake v i x) (put i y) =
      (if i.val<6 then br (rowTake v i x) (put i y) else 0) -
      (if 6 ≤ i.val then br (rowPut v i y) (take i x) else 0) := by
    split_ifs <;> first | omega | simp only [s];ring
  conv_rhs at a => arg 2; ext i; rw [q i]
  rw [Finset.sum_sub_distrib,← b] at a
  linarith only [a]

lemma cross_complement {w v : Coeff} (hw : skew w) (iv : inside w)
    (hv : skew v) (cv : cross v) (x y : Space) (hx : ∀ i : Axis, i.val < 6 → put i x=0) :
    br (make v y) (make w x)^2 ≤ norm2 v * en x * (∑ i, en (rowPut w i y)) := by
  have aux (i : Axis) (hi : i.val<6) :
      br (rowTake v i y) (put i (make w x)) = -br (rowPut v i x) (rowPut w i y) := by
    have a : rowPut w i (rowTake v i y) = -rowTake v i (rowPut w i y) := by
      have hh (j : Axis) : w i j • put j (rowTake v i y) =
          -(w i j • rowTake v i (put j y)) := by
        rw [row_rel]
        by_cases k : j.val<6
        · rw [cv _ _ (by tauto),zero_smul,zero_sub,smul_neg]
        · rw [hw i j,iv j i (by omega),neg_zero,zero_smul,zero_smul,neg_zero]
      have linear : rowTake v i (∑ j, w i j • put j y) = ∑ j, w i j • rowTake v i (put j y) := by
        simp only [rowTake,map_sum,map_smul,Finset.smul_sum,smul_smul]
        rw [Finset.sum_comm]
        simp only [mul_comm]
      unfold rowPut
      rw [linear,← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => hh j
    rw [put_make hw,hx i hi,show make w 0=0 by simp [make,rowTake],zero_add,
      br_flip,row_adj,a,br_neg,row_adj]
  have t := controlled hv cv x (fun i => rowPut w i y) true
  simp only [decide_eq_true_eq] at t
  rw [outer_pair hv cv]
  have q (i : Axis) : (if i.val<6 then br (rowTake v i y) (put i (make w x)) else 0) =
      -(if i.val<6 then br (rowPut v i x) (rowPut w i y) else 0) := by
    split
    · exact aux i (by assumption)
    · exact neg_zero.symm
  simp only [q,Finset.sum_neg_distrib,neg_sq]
  exact t.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
    by split; exact le_rfl; exact en_pos _) (mul_nonneg (by unfold norm2; positivity) (en_pos _)))

end MAAT.Fock.Cap.AB
