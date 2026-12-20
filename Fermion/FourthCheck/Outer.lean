import FourthCheck.Dual
import Fourth
noncomputable section
namespace MAAT.Fock.Cap.AB
open MAAT.Cone MAAT.Heavy MAAT.Fock.Tail MAAT.Fock.Cut MAAT.Fock.Rigidity MAAT.Fermion
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192

def freeO : Op := ∑ i : Axis, if i.val<6 then (take i).comp (put i) else 0
lemma freeval (x : Space) :
    freeO x=∑ i : Axis, if i.val<6 then take i (put i x) else 0 := by
  simp only [freeO,LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by split <;> rfl

lemma decO (x : Space) (i : Axis) (hi : i.val<6) :
    freeO (put i x)=put i (freeO x)-put i x := by
  have hh (j : Axis) :
      (if j.val<6 then take j (put j (put i x)) else 0) =
      (if j.val<6 then put i (take j (put j x)) else 0)-(if i=j then put i x else 0) := by
    by_cases h : i=j
    · subst j
      rw [if_pos hi,if_pos hi,if_pos rfl,car i i,if_pos rfl]
      have z : put i (put i x) = 0 := by
        have a := put_put i i x
        funext s
        have b := congrFun a s
        rw [Pi.neg_apply] at b
        change _ = (0:ℝ)
        linarith only [b]
      rw [z,map_zero,sub_zero,sub_self]
    simp only [if_neg h,sub_zero]
    split
    · rw [put_put _ i,map_neg,car i j,if_neg h,zero_sub]
    · rfl
  rw [freeval,freeval]
  simp only [hh,map_sum,Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.mem_univ,if_true,
    apply_ite (put i),map_zero]

lemma freeF (X : Four) : freeO (amp0 (F X))=(3:ℝ) • amp0 (F X) := by
  let x := amp0 (F X)
  have a : ∑ i, put i (take i x) = (4:ℝ) • x := by
    simpa [Frame.level,direct] using amp0_level (F X)
  have k : (∑ i : Axis, if 6 ≤ i.val then put i (take i x) else 0)=x := by
    have tsum (f : Axis → Space) : (∑ i : Axis, if 6 ≤ i.val then f i else 0) =
        f 6+f 7+f 8+f 9 := by
      simp only [Axis,Fin.sum_univ_succ]
      norm_num [add_assoc]
      rfl
    rw [tsum]
    funext s
    by_cases h : deg s=1
    · simp only [Pi.add_apply,put_take_at]
      unfold deg hit at h
      split_ifs at * <;> first | omega | simp_all
    · have h' : x s=0 := amp_layer X 1 s h
      simp [put_take_at,h']
  have q (i : Axis) : (if i.val<6 then take i (put i x) else 0) =
      (if i.val<6 then (1:ℝ) else 0) • x - put i (take i x) +
        (if 6 ≤ i.val then put i (take i x) else 0) := by
    rw [car' i i,if_pos rfl]
    split_ifs <;> first | omega | simp
  have six : ∑ i : Axis, (if i.val<6 then (1:ℝ) else 0) = 6 := by
    simp only [Axis,Fin.sum_univ_succ]; norm_num
  change freeO x=_
  rw [freeval]
  simp only [q,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_smul,six,a,k]
  change (6:ℝ) • x - (4:ℝ) • x + x = (3:ℝ) • x
  module

lemma counts_pair {w : Coeff} (hw : skew w) (iw : inside w) {x : Space} {t : ℝ}
    (h : freeO x=t • x) : freeO (kill w x) = (t-2) • kill w x := by
  have r (i j : Axis) : freeO (w i j • put j (put i x)) =
      (t-2) • w i j • put j (put i x) := by
    by_cases a : i.val<6
    · by_cases b : j.val<6
      · rw [map_smul,decO _ _ b,decO _ _ a,h,map_sub,map_smul,map_smul]
        module
      rw [hw,iw j i (by omega),neg_zero,zero_smul,map_zero,smul_zero]
    rw [iw i j (by omega),zero_smul,map_zero,smul_zero]
  unfold kill rowPut
  simp only [map_smul, map_sum,Finset.smul_sum]
  simp only [← map_smul] at r
  simp_rw [smul_comm (t-2) (2:ℝ)⁻¹]
  simp only [map_smul] at r
  simp only [r]

lemma free_energy (x : Space) : (∑ i : Axis, if i.val<6 then en (put i x) else 0) =
    br (freeO x) x := by
  rw [freeval,br_sum]
  exact Finset.sum_congr rfl fun i _ => by split <;> simp [en,coadj i x (put i x)]

end MAAT.Fock.Cap.AB
