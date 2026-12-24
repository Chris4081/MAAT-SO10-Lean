import BFProj.Mixed
import BFProj.Common
import BFProj.Joint
import PairAxis.Complete

/-! Simultaneous compression of the top and middle projections.
Both inequalities use the same frame and the same C-block. -/
noncomputable section
namespace BFProj
open Fock16 Holes16 Fields16 DeletionFock16 Purity16
open scoped InnerProductSpace
set_option maxHeartbeats 5500000

theorem coupled (x : Space) (hx : grade 4 x) (unit : ‖x‖^2 = 1) :
    Data (FourCut.M x) (FourCut.Vout x) (FourCut.occupation x) := by
  obtain ⟨v,hv,gv,pr⟩ := normal (TopMap16.top x)
  obtain ⟨u,z,hu,hz,zl,zr,bound⟩ := minimum v hv gv
  obtain ⟨J,hJ,hvout,_⟩ := VDrop16.packet x
  obtain ⟨U,R,h,P,Q,Y,Z,re,hU,hR,hh,cap,pp,qq,yy,zz,topb,r⟩ := estimate hx J hJ v hv pr z bound
  have hb : h ≤ mass first x 1 := by linarith only [cap,mul_nonneg zl (FourCut.nonneg x 1)]
  obtain ⟨D,kc⟩ := K_frame x hx v hv gv pr u hu z hz zl zr bound
  obtain ⟨T,ij,tot,zc⟩ := cf_frame x J hJ D
  let C := Blocks16.C x
  have ct : left D C^2+right D C^2+mid D C^2=mass first x 2 := by
    rw [Blocks16.mass_C,CF16.sq_inv Blocks16.B D,CF16.split D (Blocks16.C_skew x),mid_sq]
    rfl
  obtain ⟨q,g,s,t,i,j,n,ic,ijc,qc,gc,kk,fs⟩ := PairAxis.combine
    ((Real.sqrt z+Real.sqrt (4-3*z))/2) (Real.sqrt (1-2*z))
    (left D C) (right D C) (left D T) (right D T) (mid D C) (mid D T)
    _ _ _ _ (by positivity) (Real.sqrt_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (norm_nonneg _) (norm_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (FourCut.nonneg x 3) ij tot ct kc zc
  have cm : Common q g := ⟨z,_,_,s,t,i,j,zl,zr,rfl,rfl,n,ic,ijc,qc,gc⟩
  refine ⟨_,_,_,_,U,R,h,q,g,P,Q,Y,Z,|VDrop16.z x J|,FourCut.nonneg x 0,FourCut.nonneg x 1,
    FourCut.nonneg x 2,FourCut.nonneg x 3,hU,hR,hh,hb,?_,(FourCut.four x hx unit).2.2.1.symm,
    cm,pp,qq,yy,zz,?_,topb.trans (add_le_add le_rfl kk),?_⟩
  · rw [add_assoc (_+_+_+_),← re,total_mass,unit]
  · rw [sq_abs]
    exact fs
  · rw [FourCut.Vout,hvout,Real.sqrt_sq_eq_abs]
    exact (abs_add_le _ _).trans (add_le_add r le_rfl)

#print axioms coupled
end BFProj
