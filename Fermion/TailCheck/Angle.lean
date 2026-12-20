import BridgeCheck.ComplexBlock
import BridgeCheck.Transfer
noncomputable section
namespace MAAT.Bridge
set_option maxHeartbeats 3200000
/-- Uniform angular estimate before using any transverse Hessian input. -/
theorem angle_cap {a b d e δ V : ℝ} {l : Frame3} {s : Central}
    (h : Inputs a b (mass s) d e δ V) (link : 0.56*loss l s ≤ V) :
    angle l < 0.0074 := by
  obtain ⟨near,_,_,_⟩ := directed h link
  have v := window h
  have g := (joint l s).2.2 near
  obtain ⟨_,_,p,r⟩ := signs l s
  have chance : 2*(mass s-1/3)^2 + V ≤ 0.00475 := by
    have sm := h.near
    unfold budget at sm
    linarith only [v.loss,sm,h.hb,h.hd]
  by_contra! h'
  linarith only [g,link,chance,r,mul_le_mul_of_nonneg_right h' p,
    sq_nonneg (mass s-1/3+0.56*3.486*0.0074/4)]
end MAAT.Bridge
#print axioms MAAT.Bridge.angle_cap

namespace MAAT.Bridge
theorem complex_angle {a b d e δ V : ℝ} {l : Frame3} {c : Ninety}
    (h : Inputs a b (rawMass c) d e δ V)
    (bound : (a+3*e+2*rawMass c)^2/3 + 4*rawMass c*e - V ≤
      4*a*e + 4*(rawMass c)^2/3 + 4*Real.sqrt (a*e/3)*rawCross l c + 4*e*rawLine l c) :
    angle l < 0.0074 := by
  obtain ⟨m,q,v,_⟩ := all_coordinates l c
  rw [← m] at h
  rw [← m,← q,← v] at bound
  exact angle_cap h (lower_loss h bound)
end MAAT.Bridge
namespace MAAT.Fock.Cap.AB
open MAAT.Cone MAAT.Heavy MAAT.Fock.Tail MAAT.Fock.Cut MAAT.Fock.Rigidity MAAT.Fermion MAAT.Bridge
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192
theorem real_angle (X : Four) (n : N X=1) (p : p₁ X=7/54) (goal : 89/972 ≤ p₂ X)
    (small : budget (8/3-Cut.H X) (O X) ≤ 0.01)
    (l : Frame3) (s : Central) (coord : Coordinates X l s) :
    angle l < 0.0074 := by
  have i := field_input X n p goal small
  rw [← coord.mass_eq] at i
  apply angle_cap (l:=l) i
  apply lower_loss i
  have q : en (mix (E X) (A X)) ≤ 4*N (E X)*N (A X) := by_head X (A X)
  have ex : en (even4 X) = en (mix (E X) (A X))+
      2*br (mix (E X) (A X)) (oct0 (C X))+en (oct0 (C X)) := by
    unfold even4
    simpa using expand_en (mix (E X) (A X)) (oct0 (C X)) (-1)
  unfold deficit
  rw [coord.mass_eq,ex,coord.cross_eq,coord.lower_eq]
  linarith only [q,center_sq X]

end MAAT.Fock.Cap.AB
#print axioms MAAT.Bridge.complex_angle
#print axioms MAAT.Fock.Cap.AB.real_angle
