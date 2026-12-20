import EdgeCheck.General
import Edge
noncomputable section
namespace MAAT.Fock.Cap.AB
open MAAT.Cone MAAT.Heavy MAAT.Fock.Tail MAAT.Fock.Cut MAAT.Fock.Rigidity MAAT.Fermion
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

lemma full_inner (X : Four) (i : Axis) (hi : 6 ≤ i.val) : put i (eat (E X) full)=0 := by
  have a (b c d : Axis) : e (E X) i b c d = 0 := by
    have q : ∀ b c d : Axis, deg {i,b,c,d} ≠ 0 := by
      fin_cases i <;> norm_num at hi
      all_goals intro b c d; simp [deg,hit]
    unfold e pick
    split <;> simp [E,Cut.block,q]
  rw [dual4_down]
  simp [tri0,tri1,tri2,tri3,a,Frame.build]

lemma top_pair {w : Coeff} (hw : skew w) (tw : onlyTop w) {x : Space}
    (h : ∀ j : Axis, 6 ≤ j.val → put j x=0) (i : Axis) : rowPut w i x=0 := by
  have a (j : Axis) : w i j • put j x=0 := by
    by_cases hj : j.val<6
    · rw [hw,tw _ _ hj,neg_zero,zero_smul]
    rw [h _ (by omega),smul_zero]
  simp [rowPut,a]

lemma top_kill {w : Coeff} (_hw : skew w) (tw : onlyTop w) {x : Space}
    (h : ∀ j : Axis, 6 ≤ j.val → put j x=0) : kill w x=0 := by
  have a (i : Axis) : rowPut w i (put i x)=0 := by
    by_cases hi : i.val<6
    · simp [rowPut,tw _ _ hi]
    simp [h i (by omega),rowPut]
  simp [kill,a]

lemma row_make (w v : Coeff) (i : Axis) (x : Space) :
    rowTake v i (make w x)=make w (rowTake v i x) := by
  have a (k : Space) : br (rowTake v i (make w x)) k=br (make w (rowTake v i x)) k := by
    rw [row_adj,br_flip,dual_pair,← killPut,← row_adj,br_flip,dual_pair]
  apply sub_eq_zero.mp
  apply vanishes
  rw [en,br_sub,a,sub_self]

lemma row_contraction {w : Coeff} (hw : skew w) (tw : onlyTop w)
    (X : Four) (v : Coeff) (i : Axis) (hi : innerRow v i) :
    en (rowTake v i (make w (eat (E X) full)))+
      (∑ j, (∑ k, w j k*v i k)^2)*N (E X) = norm2 w*(rn v i*N (E X)) := by
  let x := eat (E X) full
  have hx : en x=N (E X) := dual4_norm _
  have f (j : Axis) : put j (rowTake v i x) = v i j • x-rowTake v i (put j x) := row_rel _ _ _ _
  have a (j : Axis) (hj : 6 ≤ j.val) : put j (rowTake v i x)=v i j • x := by
    rw [f,full_inner X j hj];simp [rowTake]
  have b (j : Axis) : rowPut w j (rowTake v i x) = (∑ k, w j k*v i k) • x := by
    rw [rowPut,Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : k.val < 6
    · rw [hw,tw _ _ hk];simp
    rw [a k (by omega),smul_smul]
  have q : rowPut v i x=0 := by
    have l (k : Axis) : v i k • put k x = 0 := by
      by_cases hk : k.val < 6
      · rw [hi k hk,zero_smul]
      rw [full_inner X k (by omega),smul_zero]
    simp [rowPut,l]
  have n := row_pyth v i x
  rw [q,show en 0=0 from br_zero _,add_zero,hx] at n
  have z : kill w (rowTake v i x) = 0 := by
    have e (j : Axis) : rowPut w j (put j (rowTake v i x))=0 := by
      by_cases hj : j.val<6
      · simp [rowPut,tw _ _ hj]
      rw [a j (by omega)]
      simp only [rowPut,map_smul,smul_comm (w j _),← Finset.smul_sum]
      change v i j • rowPut w j x=0
      rw [top_pair hw tw (full_inner X),smul_zero]
    simp [kill,e]
  have r := commutator hw (rowTake v i x)
  simp only [b,en_smul,hx,z,n,show en 0=0 from br_zero _,zero_add,← Finset.sum_mul] at r
  rw [row_make]
  exact r

end MAAT.Fock.Cap.AB
