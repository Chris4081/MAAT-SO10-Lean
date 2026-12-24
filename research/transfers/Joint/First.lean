import BFProj.Packet
import Range91.Threshold
import Finish

/-! Feed the two-axis transfer to the earlier scalar certificate. The equal
auxiliary strengths below encode a sharp upper envelope, not extra
equalities imposed on the input. -/
noncomputable section
namespace BFProj
open Fock16 Purity16 Paper16 FourCut Finset
set_option maxHeartbeats 4200000

theorem toShared {m v L : ℝ} (h : Blocks m v L) : SharedR.Blocks m v L := by
  obtain ⟨a,b,c,d,U,R,h,z,l,n,p,q,r,s,t,ha,hb,hc,hd,hU,hR,tot,deg,hh,hzmax,
    hz,hz1,el,en,hl,hn,pp,qq,rr,ss,tt,m0,v0⟩ := h
  let w := Real.sqrt ((1-z)/2)
  have hw : w^2 = (1-z)/2 := Real.sq_sqrt (by linarith only [hz1])
  refine ⟨a,b,c,d,U,R,h,z,l,n,w,w,(l+n)/2,p,q,r,s,t,ha,hb,hc,hd,hU,hR,tot,deg,hh,hzmax,
    hz,hz1,el,en,hl,hn,by linarith only [hw],?_,pp,qq,rr,ss,tt,m0,v0⟩
  linear_combination (l+3*n)/8 * el + (3*l+n)/8 * en - 2*l * hw

theorem shared_cut (x : Space) (hx : grade 4 x) (unit : ‖x‖^2 = 1) :
    SharedR.Top4 (CPair.wt (CPair.coeff x)) (occupation x) ((4-occupation x)^2/4) := by
  obtain ⟨_,_,_,w,q,_,m⟩ := four x hx unit
  exact ⟨M x,Vout x,norm_nonneg _,Real.sqrt_nonneg _,
    by linarith only [q,sq_nonneg (Yout x)],by linarith only [w,q],m,
    toShared (packet x hx unit)⟩

theorem first_cut (x : Space) (hx : grade 4 x) (unit : ‖x‖^2 = 1)
    (lo : 2.5921 ≤ occupation x) : CPair.wt (CPair.coeff x) < 251/200 := by
  have hi := (four x hx unit).1
  apply SharedR.finish _ _ _ lo hi _ (shared_cut x hx unit)
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (sub_nonneg.mpr hi) (sub_le_sub_left lo 4) 2) (by norm_num)
end BFProj

namespace CPair
open Paper16

theorem unrestricted91885 (x : Input) (unit : ∑ i, ‖x i‖^2 = 1) (p : P₁ x = 7/54) :
    972 * P₂ x < 91.885 := by
  by_contra! h
  obtain ⟨U,_,hx,n,_,_,lo,hw,_⟩ := necessary91885 x unit p h
  exact (not_lt.mpr hw) (BFProj.first_cut _ hx n lo)

theorem real91885 (x : Fin 210 → ℝ) (unit : ∑ i, (x i)^2 = 1)
    (p : P₁ (fun i => (x i:ℂ)) = 7/54) : 972*P₂ (fun i => (x i:ℂ)) < 91.885 :=
  unrestricted91885 _ (by simpa only [Complex.norm_real,Real.norm_eq_abs,sq_abs] using unit) p

end CPair
#print axioms BFProj.toShared
#print axioms BFProj.shared_cut
#print axioms BFProj.first_cut
#print axioms CPair.unrestricted91885
#print axioms CPair.real91885
