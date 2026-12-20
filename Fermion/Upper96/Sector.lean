import Purity.RealEquality
import MAATSO10.FourSector
import Upper96

noncomputable section
namespace MAAT.Fock.Cap
open MAAT.Cone MAAT.Fock.Tail MAAT.Fock.Cut MAAT.Fock.Rigidity
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

/-- Axis 6 through 9 are the distinguished four. -/
def core (X : Four) : Space := fun s => if deg s = 4 then oct0 X s else 0
def inside (w : Coeff) := ∀ i j, 6 ≤ i.val → w i j = 0

lemma core_level (X : Four) : direct.level 8 (core X) := by
  change ∑ i, put i (take i (core X)) = _
  funext s
  have a : ∑ i, put i (take i (oct0 X)) = (↑(8:ℕ):ℝ) • oct0 X := oct0_level X
  have b := congrFun a s
  simp only [Finset.sum_apply,put_take_at,Pi.smul_apply,smul_eq_mul] at b ⊢
  by_cases h : deg s = 4
  · simpa only [core,h,if_true] using b
  · simp [core,h]

lemma dual_inside (X : Four) : inside (dual2 (core X)) := by
  intro i j hi
  have k : deg ((Finset.univ.erase j).erase i) ≠ 4 := by
    fin_cases i <;> norm_num at hi <;>
      simp [deg,hit] <;> split_ifs <;> decide
  simp only [dual2,put_at,core]
  split_ifs <;> simp_all only [mul_zero]

lemma support (w : Coeff) (hw : skew w) (h : inside w) (x : Space)
    (f : ∀ i j : Axis, i.val < 6 → j.val < 6 →
      put j (put i x) = 0) : kill w x = 0 := by
  unfold kill rowPut
  have a (i j : Axis) : w i j • put j (put i x) = 0 := by
    by_cases hi : i.val < 6
    · by_cases hj : j.val < 6
      · rw [f i j hi hj,smul_zero]
      · rw [hw,h j i (le_of_not_gt hj),neg_zero,zero_smul]
    · rw [h i j (le_of_not_gt hi),zero_smul]
  simp only [a,Finset.sum_const_zero,smul_zero]

lemma small_insert (s : Face) (i : Axis) (hi : i.val < 6) : deg (insert i s) = deg s := by
  have a : (6:Axis) ≠ i := by intro e; subst i; norm_num at hi
  have b : (7:Axis) ≠ i := by intro e; subst i; norm_num at hi
  have c : (8:Axis) ≠ i := by intro e; subst i; norm_num at hi
  have d : (9:Axis) ≠ i := by intro e; subst i; norm_num at hi
  simp [deg,hit,a,b,c,d]

lemma two_insert (c d : Axis) : deg {c,d} ≤ 2 := by
  revert c d
  decide +kernel

lemma kill3 (X : Four) {w : Coeff} (hw : skew w) (h : inside w) :
    kill w (eat (Cut.block X 3) full) = 0 := by
  apply support w hw h
  intro i j hi hj
  have a (c d : Axis) : e (Cut.block X 3) i j c d = 0 := by
    have q : deg {i,j,c,d} ≠ 3 := by
      rw [small_insert _ _ hi,small_insert _ _ hj]
      have := two_insert c d
      omega
    unfold e pick
    split <;> simp [Cut.block,q]
  rw [dual4_down,tri0_down]
  simp [tri1,tri2,tri3,a,Frame.build]

lemma kill2 (X : Four) {w : Coeff} (hw : skew w) (h : inside w) :
    kill w (kill w (eat (Cut.block X 2) full)) = 0 := by
  apply support w hw h
  intro i j hi hj
  have a (c d : Axis) (hc : c.val < 6) (hd : d.val < 6) :
      e (Cut.block X 2) i j c d = 0 := by
    have q : deg {i,j,c,d} ≠ 2 := by
      rw [small_insert _ _ hi,small_insert _ _ hj,small_insert _ _ hc]
      change deg (insert d ∅) ≠ 2
      rw [small_insert _ _ hd]
      decide
    unfold e pick
    split <;> simp [Cut.block,q]
  have commute (b : Axis) (x : Space) : put b (kill w x) = kill w (put b x) := by
    simp only [kill,rowPut,map_smul,map_sum,put_put b,map_neg,neg_neg]
  rw [commute,commute,dual4_down,tri0_down]
  apply support w hw h
  intro c d hc hd
  rw [tri1_down,tri2_down,tri3,a c d hc hd,zero_smul]

end MAAT.Fock.Cap
