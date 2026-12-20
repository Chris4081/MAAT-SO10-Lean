import EdgeCheck.Inner
import Edge
noncomputable section
namespace MAAT.Fock.Cap.AB
open MAAT.Cone MAAT.Heavy MAAT.Fock.Tail MAAT.Fock.Cut MAAT.Fock.Rigidity MAAT.Fermion
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

lemma reach_row {c S : Space} {D I : ℝ} (hd : 0 ≤ D) (hpI : 0 ≤ I) {v : Coeff} {i : Axis} (hc : 0 < en c)
    (good : en (rowTake v i c) ≤ (0.51+14*D)*(rn v i*en c))
    (near : (1-5*I)*en c*en S ≤ br S c ^2) :
    en (rowTake v i S) ≤ (0.517+15*D+425*I)*(rn v i*en S) := by
  let t := br S c / en c
  have a : t*en c=br S c := div_mul_cancel₀ _ hc.ne'
  have sg := en_pos (S-t • c)
  rw [expand_en,← a] at sg
  have h : en (S-t • c) ≤ 5*I*en S := by
    rw [expand_en,← a]
    rw [← a] at near
    apply le_of_mul_le_mul_left _ hc
    linarith only [near]
  have r : 0 ≤ rn v i := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have q := row_pyth v i (S-t • c)
  have e : rowTake v i (S-t • c)=rowTake v i S-t • rowTake v i c := by
    simp only [rowTake,map_sub,map_smul,smul_sub,Finset.sum_sub_distrib,
      smul_comm (v i _),Finset.smul_sum]
  rw [e,expand_en] at q
  have z := en_pos (rowTake v i S - (1.012*t) • rowTake v i c)
  rw [expand_en] at z
  linarith only [mul_nonneg (mul_nonneg r hpI) (en_pos S),z,q,en_pos (rowPut v i (S-t • c)),mul_le_mul_of_nonneg_left h r,
    mul_le_mul_of_nonneg_left good (sq_nonneg t),mul_nonneg (mul_nonneg r hd) sg,mul_nonneg r sg,mul_nonneg r (en_pos S),mul_nonneg (mul_nonneg r hd) (en_pos S)]

lemma reach_u (X : Four) (hm : 0 < en (core X)) {D I : ℝ} (hd : 0 ≤ D) (hi : 0 ≤ I)
    (h : en (core X)*N (C X)*(4*N (C X)-2*D) ≤ 3*br (oct0 (C X)) (core X)^2)
    (hc : 0.23 ≤ N (C X)) (he : 0 < N (E X))
    (q : (1-5*I)*(4*N (C X)*N (E X))*energy2 X ≤ ce X ^2)
    {w : Coeff} (hw : skew w) (tw : onlyTop w) (ew : make w full=low X) (nw : norm2 w=energy2 X)
    {v : Coeff} {i : Axis} (r : innerRow v i) :
    (1-(0.517+15*D+425*I))*norm2 w*rn v i ≤ ∑ j, (∑ k, w j k*v i k)^2 := by
  let x := eat (E X) full
  let S := make w x
  have se : en S=norm2 w * N (E X) := by
    have d := commutator hw x
    simp only [top_pair hw tw (full_inner X),top_kill hw tw (full_inner X),x,dual4_norm,
      show en 0=0 from br_zero _,Finset.sum_const_zero,add_zero,zero_add] at d
    exact d
  have p : ce X=2*br S (amp0 (C X)) := by
    rw [ce,J2,mix_comm,projection_pair,← ew,eat_make]
  have pc : 0 < N (C X) := by linarith only [hc]
  have z := (balance_general X hm (D:=0.51*N (C X)+3.125*D)
    (by linarith only [pc,hd]) (by
      linarith only [h,mul_nonneg hm.le (sq_nonneg (0.01*N (C X)-3.125*D))]) r).2
  have c : en (rowTake v i (amp0 (C X))) ≤ (0.51+14*D)*(rn v i*N (C X)) := by
    have rr : 0 ≤ rn v i := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith only [z,mul_le_mul_of_nonneg_left hc (mul_nonneg hd rr),mul_nonneg hd rr]
  have d := reach_row hd hi (S:=S) (c:=amp0 (C X)) (i:=i) (v:=v)
    (by rw [amp_norm];exact pc) (by rw [amp_norm];exact c) (by
      rw [amp_norm,se,nw];rw [p] at q;linarith only [q])
  rw [se] at d
  apply le_of_mul_le_mul_right _ he
  linarith only [d,row_contraction hw tw X v i r]

lemma reach_sum {D I : ℝ} (X : Four) (w : Coeff) (hw : skew w) (tw : onlyTop w)
    (h : ∀ (v : Coeff) (i : Axis), innerRow v i →
      (1-(0.517+15*D+425*I))*norm2 w*rn v i ≤ ∑ j, (∑ k, w j k*v i k)^2) :
    (1-(0.517+15*D+425*I))*norm2 w*N (F X) ≤ ∑ j, en (rowPut w j (eat (F X) full)) := by
  let x := eat (F X) full
  have n : (∑ i : Axis, if 6 ≤ i.val then en (put i x) else 0)=N (F X) := by
    rw [top_sum]
    simp only [x,dual4_down,tri_norm]
    have a := graded X 1
    norm_num [Cut.H,massAt] at a
    exact a
  let v (s : Face) : Coeff := fun _ k => if 6 ≤ k.val then put k x s else 0
  have a (s : Face) : innerRow (v s) 0 := by
    intro k hk
    simp [v,show ¬6 ≤ k.val by omega]
  have e (j : Axis) (s : Face) : ∑ k, w j k*v s 0 k=rowPut w j x s := by
    rw [rowPut,Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : k.val < 6
    · rw [hw j k,tw _ _ hk];simp
    simp [v,le_of_not_gt hk]
  have b : (∑ s : Face, rn (v s) 0)=N (F X) := by
    rw [← n]
    unfold rn
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    split <;> rename_i hk <;> simp [v,hk,en,br,pow_two]
  have all := Finset.sum_le_sum (s:=Finset.univ) fun s _ => h (v s) 0 (a s)
  rw [← Finset.mul_sum,b,Finset.sum_comm] at all
  simp only [e,pow_two] at all
  exact all

theorem reach_ff (X : Four) (hm : 0 < en (core X)) {D I : ℝ} (hd : 0 ≤ D) (hi : 0 ≤ I)
    (h : en (core X)*N (C X)*(4*N (C X)-2*D) ≤ 3*br (oct0 (C X)) (core X)^2)
    (hc : 0.23 ≤ N (C X)) (he : 0 < N (E X))
    (q : (1-5*I)*(4*N (C X)*N (E X))*energy2 X ≤ ce X ^2) :
    ff X ^2 ≤ (0.517+15*D+425*I)*N (F X)^2*energy2 X := by
  obtain ⟨v,hv,cv,eq,nv⟩ := low_dual X
  have a := reach_sum (D:=D) (I:=I) X v hv cv (fun _ _ => reach_u X hm hd hi h hc he q hv cv eq nv)
  have t := commutator hv (eat (F X) full)
  rw [kill_one X hv cv,show en 0=0 from br_zero _,zero_add,dual4_norm,← eat_make,eq] at t
  have k := br_cs (eat (F X) (low X)) (amp0 (F X))
  rw [amp_norm] at k
  change br (oct0 (F X)) (low X)^2 ≤ _
  rw [oct_br,← nv]
  linarith only [k,mul_le_mul_of_nonneg_right a (nn (F X)),
    congrArg (fun r : ℝ => r*N (F X)) t]

end MAAT.Fock.Cap.AB
