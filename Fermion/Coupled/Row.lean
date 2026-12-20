import Coupled.Complement
noncomputable section
namespace MAAT.Fock.Cap.AB
open MAAT.Cone MAAT.Heavy MAAT.Fock.Tail MAAT.Fock.Cut MAAT.Fock.Rigidity MAAT.Fermion
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192


lemma graded (X : Four) (j : ℕ) :
    Cut.H (Cut.block X j) = (j:ℝ)*massAt X j := by
  have eq (s : Face) : (if 6 ∈ s then (1:ℝ) else 0)+(if 7 ∈ s then 1 else 0)+
      (if 8 ∈ s then 1 else 0)+(if 9 ∈ s then 1 else 0) = (deg s : ℝ) := by
    simp [deg,hit]
  simp only [Cut.H,massAt,one_mass,← amp_norm,en,br,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  by_cases h : deg s=j
  · rw [← h,← eq]
    simp only [mask,amp_block,h,if_true]
    split_ifs <;> ring
  · simp [mask,amp_block,h]

lemma top_sum (f : Axis → ℝ) : (∑ i : Axis, if 6 ≤ i.val then f i else 0) =
    f 6+f 7+f 8+f 9 := by
  simp only [Axis,Fin.sum_univ_succ]
  norm_num [add_assoc]
  rfl

lemma row_bound (X : Four) {v : Coeff} (hv : skew v) (cv : cross v) :
    en (make v (eat (Cut.block X 3) full)) ≤ norm2 v * massAt X 3 := by
  let x := eat (Cut.block X 3) full
  have a : (∑ i : Axis, if 6 ≤ i.val then en (take i x) else 0) = massAt X 3 := by
    rw [top_sum]
    simp only [x,dual4_rest]
    have h := graded X 3
    norm_num [Cut.H,massAt] at h
    unfold massAt
    linarith only [h]
  have c := controlled hv cv (make v x) (fun i => take i x) false
  simp only [decide_eq_false_iff_not,not_lt,a] at c
  rw [← neg_sq,← inner_pair hv cv,← en] at c
  rcases (en_pos (make v x)).eq_or_lt with h|h
  · change en (make v x) ≤ _
    rw [← h]
    exact mul_nonneg (by unfold norm2; positivity) (nn _)
  apply le_of_mul_le_mul_left _ h
  change en (make v x) * en (make v x) ≤ _
  linarith only [c]

lemma top_put (X : Four) (i : Axis) (hi : i.val<6) :
    put i (eat (Cut.block X 4) full) = 0 := by
  have a (b c d : Axis) : e (Cut.block X 4) i b c d = 0 := by
    have q : ∀ b c d : Axis, deg {b,c,d} ≠ 4 := by decide +kernel
    unfold e pick
    split <;> simp [Cut.block,small_insert _ _ hi,q]
  rw [dual4_down]
  simp [tri0,tri1,tri2,tri3,a,Frame.build]

lemma make_top (X : Four) {w : Coeff} (hw : skew w) (iv : inside w) :
    en (make w (eat (Cut.block X 4) full)) = norm2 w * massAt X 4 := by
  let x := eat (Cut.block X 4) full
  have t (i : Axis) (hi : i.val<6) : put i x=0 := top_put X i hi
  have r (i : Axis) : rowPut w i x=0 := by
    have h (j : Axis) : w i j • put j x=0 := by
      by_cases hj : j.val<6
      · rw [t j hj,smul_zero]
      rw [hw,iv j i (by omega),neg_zero,zero_smul]
    simp [rowPut,h]
  have z : kill w x=0 := by
    apply support w hw iv
    intro i j hi _
    rw [t i hi,map_zero]
  have h := commutator hw x
  simp only [r,z,show en 0=0 from br_zero _,Finset.sum_const_zero,add_zero,zero_add] at h
  rw [massAt,← dual4_norm]
  exact h

end MAAT.Fock.Cap.AB
