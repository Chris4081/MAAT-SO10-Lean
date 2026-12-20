import FourthCheck.Global4
import Edge
noncomputable section
namespace MAAT.Fock.Cap.AB
open MAAT.Cone MAAT.Heavy MAAT.Fock.Tail MAAT.Fock.Cut MAAT.Fock.Rigidity MAAT.Fermion
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

lemma dual_gram (X : Four) (i j : Axis) :
    br (tri0 X i) (tri0 X j) = br (amp1 X i) (amp1 X j) := by
  have h2 (a b : Axis) : br (tri2 X i a b) (tri2 X j a b) = br (amp3 X i a b) (amp3 X j a b) := by
    have d := holes.mass (tri2_level X i a b) (tri2 X j a b)
    have e := direct.mass (amp3_level X i a b) (amp3 X j a b)
    norm_num [show holes.down=put from rfl,show direct.down=take from rfl,tri2_down,amp3_down,tri3,amp4,br_full,br_empty] at d e
    linarith only [d,e]
  have h1 (a : Axis) : br (tri1 X i a) (tri1 X j a) = br (amp2 X i a) (amp2 X j a) := by
    have d := holes.mass (tri1_level X i a) (tri1 X j a)
    have e := direct.mass (amp2_level X i a) (amp2 X j a)
    norm_num [show holes.down=put from rfl,show direct.down=take from rfl,tri1_down,amp2_down,h2] at d e
    linarith only [d,e]
  have h0 : br (tri0 X i) (tri0 X j) = br (amp1 X i) (amp1 X j) := by
    have d := holes.mass (tri0_level X i ) (tri0 X j)
    have e := direct.mass (amp1_level X i ) (amp1 X j)
    norm_num [show holes.down=put from rfl,show direct.down=take from rfl,tri0_down,amp1_down,h1] at d e
    linarith only [d,e]
  exact h0

abbrev rn (v : Coeff) (i : Axis) := ∑ j, (v i j)^2
def innerRow (v : Coeff) (i : Axis) := ∀ j : Axis, j.val<6 → v i j=0

lemma dual_row (X : Four) (v : Coeff) (i : Axis) :
    en (rowPut v i (eat X full)) = en (rowTake v i (amp0 X)) := by
  simp only [en,rowPut,rowTake,dual4_down,amp0_down,br_sum,br_smul]
  apply Finset.sum_congr rfl
  intro j _
  rw [br_flip,br_flip (amp1 X j)]
  simp only [br_sum,br_smul,dual_gram]

lemma row_energy (v : Coeff) (i : Axis) (x y : Space) :
    br (rowTake v i x) (rowTake v i y)+br (rowPut v i x) (rowPut v i y) =
      rn v i*br x y := by
  have t := row_pyth v i (x-y)
  have a : rowTake v i (x-y)=rowTake v i x - (1:ℝ) • rowTake v i y := by
    simp [rowTake,smul_sub,Finset.sum_sub_distrib]
  have b : rowPut v i (x-y)=rowPut v i x - (1:ℝ) • rowPut v i y := by
    simp [rowPut,smul_sub,Finset.sum_sub_distrib]
  rw [a,b,expand_en,expand_en,show en (x-y) = en x-2*br x y+en y by
    simpa using expand_en x y 1] at t
  unfold rn
  linarith only [t,row_pyth v i x,row_pyth v i y]

lemma commuteInner {w v : Coeff} (hw : skew w) (iw : inside w) {i : Axis}
    (hi : innerRow v i) (x : Space) :
    rowPut v i (make w x) = make w (rowPut v i x) ∧
    rowTake v i (kill w x) = kill w (rowTake v i x) := by
  have first (y : Space) : rowPut v i (make w y) = make w (rowPut v i y) := by
    have h (j : Axis) : v i j • rowTake w j y = 0 := by
      by_cases a : j.val<6
      · rw [hi j a,zero_smul]
      simp [rowTake,iw j _ (by omega)]
    simp only [rowPut,put_make hw,smul_add,h,add_zero]
    simp only [make,rowTake,map_sum,map_smul,Finset.smul_sum,smul_comm (v i _)]
    simp only [← Finset.smul_sum]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_comm]
    simp only [Finset.smul_sum]
  refine ⟨first x,?_⟩
  have a (y : Space) : br (rowTake v i (kill w x)) y = br (kill w (rowTake v i x)) y := by
    rw [row_adj,br_flip,← dual_pair,← first,← row_adj,br_flip,dual_pair]
  apply sub_eq_zero.mp
  apply vanishes
  rw [en,br_sub,a,sub_self]

lemma killPut (w v : Coeff) (i : Axis) (x : Space) :
    rowPut v i (kill w x)=kill w (rowPut v i x) := by
  have a (y : Space) : br (rowPut v i (kill w x)) y = br (kill w (rowPut v i x)) y := by
    have d : make w (rowTake v i y)=rowTake v i (make w y) := by
      conv_rhs => unfold rowTake; simp only [take_make]
      simp only [make,rowTake,map_sum,map_smul,Finset.smul_sum,smul_comm (v i _)]
      symm
      simp only [← Finset.smul_sum]
      congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_comm]
      simp only [Finset.smul_sum]
    rw [← row_adj,br_flip,← dual_pair,d,row_adj,br_flip,dual_pair]
  apply sub_eq_zero.mp
  apply vanishes
  rw [en,br_sub,a,sub_self]

lemma row_scale (v : Coeff) (i : Axis) (x y : Space) :
    rowTake v i (x-y)=rowTake v i x-rowTake v i y ∧
    rowPut v i (x-y)=rowPut v i x-rowPut v i y := by
  simp [rowPut,rowTake,Finset.sum_sub_distrib,smul_sub]

end MAAT.Fock.Cap.AB
