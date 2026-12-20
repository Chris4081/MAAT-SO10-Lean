import BridgeCheck.Field
noncomputable section
namespace MAAT.Fock.Cap.AB
open MAAT.Cone MAAT.Heavy MAAT.Fock.Tail MAAT.Fock.Cut MAAT.Fock.Rigidity MAAT.Fermion MAAT.Bridge
set_option maxHeartbeats 5400000
set_option maxRecDepth 8192
theorem field_cost (X : Four) (n : N X=1) (p : p₁ X=7/54)
    (small : budget (8/3-Cut.H X) (O X) ≤ 0.01) :
    wedgeSq X + deficit X ≤ cost (8/3-Cut.H X) (N (B X)) (N (C X)) (N (F X)) := by
  obtain ⟨nm,nu,_,nl⟩ := totals X
  have sm : 2*(8/3-Cut.H X)+7*(N (B X)+N (F X)) ≤ 0.01 := small
  have gap := nonnegative_gap X n p
  have hb := nn (B X)
  have hc := nn (C X)
  have hd := nn (F X)
  have t : N (A X)+N (B X)+N (C X)+N (F X)+N (E X)=1 := by
    unfold A B C F E; unfold massAt at nm nu; linarith only [nm,nu,n]
  have oc : 4*N (A X)+3*N (B X)+2*N (C X)+N (F X)=Cut.H X := by
    unfold A B C F;unfold massAt at nl;linarith only [nl]

  have Eeq : N (E X) = 1/3-N (C X)/2+(8/3-Cut.H X)/4-N (B X)/4-3*N (F X)/4 :=
    by linarith only [oc,t]
  have ce0 : N (C X)*N (E X) ≤ 0.0561 := by
    have e : N (E X) ≤ 0.3346-N (C X)/2 := by linarith only [Eeq,sm,hb,hd]
    linarith only [mul_le_mul_of_nonneg_left e hc,sq_nonneg (N (C X)-0.3346)]
  have m : en (core X) ≤ 0.965^2 := by
    have s := sector X n
    have h := pow_le_pow_left₀ (show 0 ≤ 6-Cut.H X by linarith only [gap])
      (show 6-Cut.H X ≤ 10/3+0.005 by linarith only [sm,hb,hd]) 2
    linarith only [s,h]
  have te : en (mix (E X) (B X)) ≤ 4*N (E X)*N (B X) := by_head X (B X)
  have tf : en (mix (F X) (C X)) ≤ 6*N (C X)*N (F X) := cf X
  obtain ⟨bh,zh⟩ := cross_bounds (y:=bf X) hb hd hc (en_pos _) m ce0 (odd X)
    te tf (br_cs _ _)
  have zeq : Z X = en (mix (E X) (B X))+2*br (mix (E X) (B X)) (mix (F X) (C X))+
      en (mix (F X) (C X)) := by
    rw [Z,band_eq]
    simpa using expand_en (mix (E X) (B X)) (mix (F X) (C X)) (-1)
  have hg : 0 ≤ energy2 X := (low_energy X) ▸ en_pos (low X)
  have fl := ff_cap hd hg (by linarith only [sm,hb,gap]) ce0 (low_parts X)
    (low_bounds X).1 (low_bounds X).2
  have q : N (A X)+3*N (E X)+2*N (C X) =
      5/3+(8/3-Cut.H X)/2-1.5*N (B X)-2.5*N (F X) := by linarith only [oc,t]
  unfold cost deficit
  rw [q,← Eeq]
  linarith only [bridge_residual X,bh,zh,te,tf,zeq,fl]

theorem field_input (X : Four) (n : N X=1) (p : p₁ X=7/54) (goal : 89/972 ≤ p₂ X)
    (small : budget (8/3-Cut.H X) (O X) ≤ 0.01) :
    Inputs (N (A X)) (N (B X)) (N (C X)) (N (F X)) (N (E X)) (8/3-Cut.H X) (deficit X) := by
  obtain ⟨nm,nu,_,nl⟩ := totals X
  have gap := nonnegative_gap X n p
  have hb := nn (B X)
  have hc := nn (C X)
  have hd := nn (F X)
  have t : N (A X)+N (B X)+N (C X)+N (F X)+N (E X)=1 := by
    unfold A B C F E; unfold massAt at nm nu; linarith only [nm,nu,n]
  have oc : 4*N (A X)+3*N (B X)+2*N (C X)+N (F X)=Cut.H X := by
    unfold A B C F;unfold massAt at nl;linarith only [nl]
  refine ⟨nn _,hb,hc,hd,nn _,gap,t,by linarith only [oc],?_,deficit_pos X,small⟩
  linarith only [field_cost X n p small,(identities X n).2,goal,p]

theorem real_window (X : Four) (n : N X=1) (p : p₁ X=7/54) (goal : 89/972 ≤ p₂ X)
    (small : budget (8/3-Cut.H X) (O X) ≤ 0.01) :
    Window (N (A X)) (N (B X)) (N (C X)) (N (F X)) (N (E X)) (8/3-Cut.H X) (deficit X) :=
  MAAT.Bridge.window (field_input X n p goal small)
end MAAT.Fock.Cap.AB
#print axioms MAAT.Fock.Cap.AB.field_input
#print axioms MAAT.Fock.Cap.AB.real_window
