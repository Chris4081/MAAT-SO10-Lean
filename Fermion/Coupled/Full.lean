import Coupled.Rest
import Coupled.Challenge
noncomputable section
namespace MAAT.Fock.Cap.AB
open MAAT.Cone MAAT.Heavy MAAT.Fock.Tail MAAT.Fock.Cut MAAT.Fock.Rigidity MAAT.Fermion
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192


/-- Actual data with the two-level spectrum. Includes all five projected
    equations, the previous relaxation, the two filters and the Bessel budget. -/
theorem full_transfer {X : Four} (hd : TM X=Matrix.diagonal levels) (n : N X=1)
    {μ ν : ℝ} (st : Critical X μ ν) (hw : 0 < wedgeSq X) (hm : 0 < en (core X)) :
    ∃ x y z m U R h q r,
      screen (N (A X)) (N (B X)) (N (C X)) (N (F X)) (N (E X))
        x y z (en (core X)) (Z X) (energy2 X) (Z X+2*energy2 X) (wedgeSq X) (V X)
        (J X) μ m (be X) U R h q r ∧
      more (N (B X)) (N (C X)) (N (F X)) (N (E X)) (en (core X)) (Z X)
        (energy2 X) (wedgeSq X) μ m x y z (be X) U R q r (ce X) (ff X) ∧
      x*m=ax X ∧ y*m=bf X ∧ z*m=br (oct0 (C X)) (core X) := by
  obtain ⟨x,y,z,m,U,R,h,q,r,w,ex,ey,ez⟩ := transfer hd n st hw hm
  refine ⟨x,y,z,m,U,R,h,q,r,w,?_,ex,ey,ez⟩
  obtain ⟨_,_,mm,_,part,_,_,_⟩ := w
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,budget⟩ := part
  obtain ⟨a,b,c⟩ := remaining hd n st
  obtain ⟨d,e⟩ := low_bounds X
  refine ⟨low_parts X,by rw [ex];exact a,by rw [ey];exact b,?_,d,e,?_,budget,mm⟩
  · rw [mul_assoc (2:ℝ) z m,ez];exact c
  · have g := br_cs (mix (E X) (B X)) (band X)
    have k := mul_le_mul_of_nonneg_right (by_head X (B X)) (en_pos (band X))
    change en (mix (E X) (B X))*en (band X) ≤ 4*N (E X)*N (B X)*en (band X) at k
    unfold be Z
    linarith only [g,k]

end MAAT.Fock.Cap.AB
