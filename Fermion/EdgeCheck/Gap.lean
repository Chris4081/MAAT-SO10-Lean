import EdgeCheck.Wide
import EdgeCheck.Full
noncomputable section
namespace MAAT.Fock.Cap.AB
open MAAT.Cone MAAT.Heavy MAAT.Fock.Tail MAAT.Fock.Cut MAAT.Fock.Rigidity MAAT.Fermion
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def distanceEdge (X : Four) := ∑ i, ∑ j,
    (T X i j-(if i=j then levels i else 0))^2

theorem gap_identity (X : Four) (n : N X=1) (p : p₁ X=7/54) :
    distanceEdge X=8/9*(8/3-Cut.H X) := by
  let Q : Axis → Axis → ℝ := fun i j => if i=j then levels i else 0
  have g : sqNorm Q=56/27 := by
    have t (i : Axis) : ∑ j, (Q i j)^2=(levels i)^2 := by
      rw [Finset.sum_eq_single i]
      · simp [Q]
      · intro j _ hj
        simp [Q,Ne.symm hj]
      · simp
    unfold sqNorm
    simp only [t]
    norm_num [Axis,levels,Fin.sum_univ_succ]
  have h (i : Axis) : ∑ j, (T X i j-Q i j)^2 =
      (∑ j, (T X i j)^2) + (∑ j, (Q i j)^2)
      - (4/9*T X i i+8/9*(if 6 ≤ i.val then T X i i else 0)) := by
    simp only [sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib]
    have r : (∑ j, 2*T X i j*Q i j) =
        4/9*T X i i+8/9*(if 6 ≤ i.val then T X i i else 0) := by
      rw [Finset.sum_eq_single i]
      · simp only [Q,if_true,levels]
        split_ifs <;> first | ring1 | omega
      · intro j _ hj
        simp [Q,Ne.symm hj]
      · simp
    rw [r]
    ring
  have tr := (purities X).1
  change 16*p₁ X = _ at tr
  rw [p] at tr
  change ∑ i, ∑ j, (T X i j-Q i j)^2 = _
  simp only [h,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,axis_total,n,top_sum]
  unfold sqNorm at tr g
  unfold Cut.H
  linarith only [tr,g]

lemma nonnegative_gap (X : Four) (n : N X=1) (p : p₁ X=7/54) :
    0 ≤ 8/3-Cut.H X := by
  have h : 0 ≤ distanceEdge X :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith only [h,gap_identity X n p]

theorem necessary_gaps (X : Four) (n : N X=1) (p : p₁ X=7/54)
    (goal : 89/972 ≤ p₂ X) (pos : 0 < O X) :
    (O X ≤ 1/500 → (3/100)*O X < 8/3-Cut.H X ∧ (2/75)*O X < distanceEdge X) ∧
    (O X ≤ 1/10000 → (3/40)*O X < 8/3-Cut.H X ∧ O X/15 < distanceEdge X) := by
  have a := nonnegative_gap X n p
  have b := gap_identity X n p
  constructor
  · intro l
    have j := wide_defect X n p goal a pos (by linarith only [l])
    exact ⟨j,by linarith only [b,j]⟩
  · intro l
    have j := defect_lower X n p goal a pos (by linarith only [l])
    exact ⟨j,by linarith only [b,j]⟩

theorem even_edge (X : Four) (n : N X=1) (l : Cut.H X=8/3) (o : O X=0) :
    wedgeSq X ≤ 31/27-2*(N (C X)-1/3)^2 := by
  have z := adaptive_band X n
  rw [o] at z
  have m := sector X n
  rw [l] at m
  have hb : N (B X)=0 := by
    change N (B X)+N (F X)=0 at o
    linarith only [o,nn (B X),nn (F X)]
  have hd : N (F X)=0 := by
    change N (B X)+N (F X)=0 at o
    linarith only [hb,o]
  have g : energy2 X ≤ 4*N (C X)*N (E X) := by
    have a := low_parts X
    obtain ⟨b,t⟩ := low_bounds X
    rw [hd] at t
    have j : ff X=0 := sq_eq_zero_iff.mp (by linarith only [t,sq_nonneg (ff X)])
    rw [j,add_zero] at a
    rw [a] at b
    by_contra! h
    linarith only [b,mul_pos (sub_pos.mpr h) (show 0<energy2 X by
      linarith only [h,mul_nonneg (nn (C X)) (nn (E X))])]
  obtain ⟨a,b,_,t⟩ := totals X
  have e : N (E X)=1/3-N (C X)/2 := by
    unfold E C
    unfold B at hb
    unfold F at hd
    unfold massAt at a b t
    linarith only [a,b,t,n,l,hb,hd]
  rw [e] at g
  unfold energy2 at g
  linarith only [z,m,g]

theorem closed_edge (X : Four) (n : N X=1) (l : Cut.H X=8/3) (tiny : O X ≤ 1/500) :
    wedgeSq X ≤ 31/27 ∧ (wedgeSq X=31/27 → O X=0 ∧ N (C X)=1/3) := by
  have h : 0 ≤ O X := add_nonneg (nn (B X)) (nn (F X))
  rcases h.eq_or_lt with q|q
  · have g := even_edge X n l q.symm
    refine ⟨by linarith only [g,sq_nonneg (N (C X)-1/3)],fun e => ⟨q.symm,?_⟩⟩
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith only [g,e,sq_nonneg (N (C X)-1/3)]))
  have g := wide_exact X n l q (by linarith only [tiny])
  exact ⟨g.le,fun e => False.elim (g.ne e)⟩

end MAAT.Fock.Cap.AB
