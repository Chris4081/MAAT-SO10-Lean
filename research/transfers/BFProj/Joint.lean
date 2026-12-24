import BFProj.Cost
import BFProj.Blocks
import Global.Four

/-! The norming form of the top and the probe of the middle output
both belong to the same input. -/
noncomputable section
namespace BFProj
open Fock16 Holes16 Fields16 DeletionFock16 Purity16
open scoped InnerProductSpace
set_option maxHeartbeats 4200000

theorem cf (X : X10) (J : VDrop16.Probe) (hJ : CF16.mass basis J = 1) :
    |VDrop16.z X J|^2 ≤ 6*mass first X 2*mass first X 3 := by
  obtain ⟨D,_⟩ := Holes16.frame basis J hJ
  obtain ⟨ρ,i,j,f,g,eq,hi,_,cc,_,zz⟩ := VDrop16.mixed X J hJ D
  have rq : ρ ≤ 1/2 := by
    nlinarith only [eq,sq_nonneg (CF16.top D J-1/2),sq_nonneg (ρ-1/2)]
  have iq : i^2+j^2 ≤ 3/2 := by linarith only [hi,rq]
  have u1 := mul_le_mul_of_nonneg_right iq (FourCut.nonneg X 2)
  rw [← cc] at u1
  have q : (i*f+j*g)^2 ≤ 3/2*mass first X 2 := by
    rw [← cc]
    linarith only [u1,sq_nonneg (i*g-j*f)]
  rw [sq_abs]
  linarith only [zz,mul_le_mul_of_nonneg_left q (FourCut.nonneg X 3)]

theorem joint (X : X10) (hx : grade 4 X) :
    ∃ (v : Ext) (u : Out) (z : ℝ) (J : VDrop16.Probe), ‖v‖=1 ∧ grade 4 v ∧
      (∀ Y, ‖⟪TopMap16.top X,TopMap16.L Y⟫_ℂ‖ ≤ ‖TopMap16.top X‖ * ‖⟪v,Y⟫_ℂ‖) ∧
      ‖u‖=1 ∧ z=1-‖lower u v‖^2 ∧ 0 ≤ z ∧ z ≤ 1/3 ∧
      (∀ y : Out, ‖lower y v‖^2 ≤ (1-z)*‖y‖^2) ∧
      Cost (mass first X 0) (mass first X 1) (mass first X 3) (mass first X 4)
        (Geom16.K X) (FourCut.M X) (VDrop16.r X J) z ∧
      |VDrop16.z X J|^2 ≤ 6*mass first X 2*mass first X 3 ∧
      FourCut.Vout X = |VDrop16.r X J+VDrop16.z X J| := by
  obtain ⟨v,hv,gv,pr⟩ := normal (TopMap16.top X)
  obtain ⟨u,z,hu,hz,zl,zr,bound⟩ := minimum v hv gv
  obtain ⟨J,hJ,hvout,_⟩ := VDrop16.packet X
  refine ⟨v,u,z,J,hv,gv,pr,hu,hz,zl,zr,bound,estimate hx J hJ v hv pr z bound,cf X J hJ,?_⟩
  rw [FourCut.Vout,hvout,Real.sqrt_sq_eq_abs]

theorem packet_of_projection (x : Space) (hx : grade 4 x) (unit : ‖x‖^2 = 1)
    (projection : ∀ (v : Ext), ‖v‖=1 → grade 4 v →
      (∀ Y, ‖⟪TopMap16.top x,TopMap16.L Y⟫_ℂ‖ ≤ ‖TopMap16.top x‖ * ‖⟪v,Y⟫_ℂ‖) →
      ∀ (u : Out), ‖u‖=1 → ∀ (z : ℝ), z=1-‖lower u v‖^2 → 0 ≤ z → z ≤ 1/3 →
      Geom16.K x ≤ ((Real.sqrt z+Real.sqrt (4-3*z))/2)*Geom16.blocks x 2) :
    Blocks (FourCut.M x) (FourCut.Vout x) (FourCut.occupation x) := by
  obtain ⟨v,u,z,J,hv,gv,pr,hu,hz,zl,zr,_,b,t,eq⟩ := joint x hx
  obtain ⟨U,R,h,P,Q,Y,Z,re,hU,hR,hh,cap,pp,qq,yy,zz,topb,r⟩ := b
  have proj := projection v hv gv pr u hu z hz zl zr
  refine ⟨_,_,_,_,U,R,h,z,Real.sqrt z,Real.sqrt (4-3*z),P,Q,Y,Z,|VDrop16.z x J|,
    FourCut.nonneg x 0,FourCut.nonneg x 1,FourCut.nonneg x 2,FourCut.nonneg x 3,hU,hR,?_,
    (FourCut.four x hx unit).2.2.1,hh,cap,zl,zr,Real.sq_sqrt zl,
    Real.sq_sqrt (by linarith only [zr]),Real.sqrt_nonneg _,Real.sqrt_nonneg _,
    pp,qq,yy,zz,t,topb.trans (add_le_add le_rfl proj),?_⟩
  · rw [add_assoc (_+_+_+_),← re,total_mass,unit]
  · rw [eq]
    exact (abs_add_le _ _).trans (add_le_add r le_rfl)

#print axioms cf
#print axioms joint
#print axioms packet_of_projection
end BFProj
