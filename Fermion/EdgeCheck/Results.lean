import EdgeCheck.Reach
import EdgeCheck.Bridge
noncomputable section
namespace MAAT.Fock.Cap.AB
open MAAT.Cone MAAT.Heavy MAAT.Fock.Tail MAAT.Fock.Cut MAAT.Fock.Rigidity MAAT.Fermion
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

/-- Three bounds on the defect needed even to tie the paired example. -/
theorem all_gaps (X : Four) (n : N X=1) (p : p₁ X=7/54)
    (goal : 89/972 ≤ p₂ X) (pos : 0 < O X) :
    (O X ≤ 3/1000 → O X/100 < 8/3-Cut.H X ∧ (2/225)*O X < distanceEdge X) ∧
    (O X ≤ 1/500 → (3/100)*O X < 8/3-Cut.H X ∧ (2/75)*O X < distanceEdge X) ∧
    (O X ≤ 1/10000 → (3/40)*O X < 8/3-Cut.H X ∧ O X/15 < distanceEdge X) := by
  refine ⟨?_, necessary_gaps X n p goal pos⟩
  intro small
  have g := reach_defect X n p goal (nonnegative_gap X n p) pos (by linarith only [small])
  exact ⟨by linarith only [g],by linarith only [g,gap_identity X n p]⟩

/-- At the endpoint the only admissible sector masses are (1/2,0,1/3,0,1/6). -/
theorem edge_masses (X : Four) (n : N X=1) (occ : Cut.H X=8/3)
    (small : O X ≤ 3/1000) :
    wedgeSq X ≤ 31/27 ∧ (wedgeSq X=31/27 →
      N (A X)=1/2 ∧ N (B X)=0 ∧ N (C X)=1/3 ∧ N (F X)=0 ∧ N (E X)=1/6) := by
  by_cases pos : 0 < O X
  · have j := reach_exact X n occ pos (by linarith only [small])
    exact ⟨j.le,fun h => False.elim (j.ne h)⟩
  have e := closed_edge X n occ (by linarith only [le_of_not_gt pos])
  refine ⟨e.1,fun v => ?_⟩
  obtain ⟨o,c⟩ := e.2 v
  change N (B X)+N (F X)=0 at o
  have b : N (B X)=0 := by linarith only [o,nn (B X),nn (F X)]
  have d : N (F X)=0 := by linarith only [o,b]
  refine ⟨?_,b,c,d,?_⟩ <;>
    obtain ⟨nm,nu,_,nl⟩ := totals X <;>
    unfold B at b <;> unfold F at d <;> unfold C at c <;>
    unfold massAt at nm nu nl <;> first | (unfold A;linarith only [n,occ,b,c,d,nm,nu,nl]) | (unfold E;linarith only [n,occ,b,c,d,nm,nu,nl])

end MAAT.Fock.Cap.AB
