import BridgeCheck.RealLoss
import BridgeCheck.Witness
import OrbitCheck.Tube
noncomputable section
namespace MAAT.Fock.Cap.AB
open MAAT.Cone MAAT.Heavy MAAT.Fock.Tail MAAT.Fock.Cut MAAT.Fock.Rigidity MAAT.Fermion MAAT.Bridge
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

lemma center_sq (X : Four) : 3*en (oct0 (C X)) ≤ 4*N (C X)^2 := by
  have t : C (C X)=C X := by
    funext s; by_cases q : deg s.val = 2 <;> simp [C,Cut.block,q]
  have eq : core (C X) = oct0 (C X) := by
    funext s
    unfold core
    split
    · rfl
    · rename_i h
      exact (oct_layer X 2 s h).symm
  have b : 3*br (oct0 (C (C X))) (core (C X))^2 ≤
      4*N (C (C X))^2*en (core (C X)) := middle (C X)
  rw [t,eq,← en] at b
  rcases (en_pos (oct0 (C X))).eq_or_lt with h|h
  · rw [← h]; nlinarith only [sq_nonneg (N (C X))]
  apply le_of_mul_le_mul_right _ h
  linarith only [b]

/-- These three identities specify the analytic coordinate-change interface.
    The existence of a frame representing X is NOT asserted here. -/
structure Coordinates (X : Four) (l : Frame3) (s : Central) : Prop where
  mass_eq : mass s=N (C X)
  cross_eq : 2*br (mix (E X) (A X)) (oct0 (C X)) =
    4*Real.sqrt (N (A X)*N (E X)/3)*totalQ l s
  lower_eq : en (J2 X)=4*N (E X)*totalLine l s

theorem bridge_transfer (X : Four) (n : N X=1) (p : p₁ X=7/54) (goal : 89/972 ≤ p₂ X)
    (small : budget (8/3-Cut.H X) (O X) ≤ 0.01)
    (l : Frame3) (s : Central) (coord : Coordinates X l s) :
    angle l ≤ 0.014 ∧ (∑ i, 3*(target s i)^2)=1/3 ∧
    witnessDist l s (N (A X)) (N (E X)) (O X) ≤ 0.60*budget (8/3-Cut.H X) (O X) ∧
    144/145 < (1-witnessDist l s (N (A X)) (N (E X)) (O X)/2)^2 := by
  have i := field_input X n p goal small
  rw [← coord.mass_eq] at i
  apply adapted (l:=l) i
  have q : en (mix (E X) (A X)) ≤ 4*N (E X)*N (A X) := by_head X (A X)
  have ex : en (even4 X) = en (mix (E X) (A X))+
      2*br (mix (E X) (A X)) (oct0 (C X))+en (oct0 (C X)) := by
    unfold even4
    simpa using expand_en (mix (E X) (A X)) (oct0 (C X)) (-1)
  unfold deficit
  rw [coord.mass_eq,ex,coord.cross_eq,coord.lower_eq]
  linarith only [q,center_sq X]

/-- At fixed occupation near the edge, a binding candidate has small even-sector
    loss without any choice of normal coordinates. -/
theorem full_real_loss (X : Four) (n : N X=1) (p : p₁ X=7/54) (goal : 89/972 ≤ p₂ X)
    (small : budget (8/3-Cut.H X) (O X) ≤ 0.01) :
    0 ≤ deficit X ∧ 2*(N (C X)-1/3)^2+deficit X ≤ 0.95*(8/3-Cut.H X)+2.5*O X :=
  ⟨deficit_pos X,(real_window X n p goal small).loss⟩

theorem local_energy (X : Four) (n : N X=1) (p : p₁ X=7/54)
    (small : budget (8/3-Cut.H X) (O X) ≤ 0.01) :
    wedgeSq X ≤ 31/27+0.00475 := by
  by_contra! h
  have goal : 89/972 ≤ p₂ X := by linarith only [h,p,(identities X n).2]
  have i := field_input X n p goal small
  have stronger : Inputs (N (A X)) (N (B X)) (N (C X)) (N (F X)) (N (E X))
      (8/3-Cut.H X) (deficit X+(wedgeSq X-31/27)) := by
    refine ⟨i.ha,i.hb,i.hc,i.hd,i.he,i.hδ,i.mass,i.occ,?_,by linarith only [h,i.nonneg],small⟩
    have q := field_cost X n p small
    linarith only [q]
  linarith only [(MAAT.Bridge.window stronger).small,i.nonneg,h]
end MAAT.Fock.Cap.AB
#print axioms MAAT.Fock.Cap.AB.full_real_loss
#print axioms MAAT.Fock.Cap.AB.bridge_transfer
#print axioms MAAT.Fock.Cap.AB.local_energy
