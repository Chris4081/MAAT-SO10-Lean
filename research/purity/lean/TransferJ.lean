import Fourth
import Sectors
import Pairing
import Singular
noncomputable section
namespace SharedJ
open PositiveCap
set_option maxHeartbeats 4200000

-- x and y are the signed complementary column families of F0 and F2.
theorem transfer (A : Sector 4 2 6) (B : Sector 24 3 8) (C : Sector 12 4 1)
    (x y : Fin 4 → V) (mid : W) (d f : ℝ)
    (h0 : ∑ i, ‖x i‖^2 = A.m) (h2 : ∑ i, ‖y i‖^2 = C.m)
    (h1 : ‖mid‖ ≤ B.m) (total : d=A.m+B.m+C.m)
    (repr : f=‖(2:ℂ) • (∑ i, wedge (x i) (y i)) + mid‖) :
    let j := A.val out2 + B.val out3 + C.val out4
    8*d*j+f^2 ≤ 12*d^2 ∧ j+f/4 ≤ 1.604*d := by
  let a := Real.sqrt A.m
  let c := Real.sqrt C.m
  have ha : a^2=A.m := Real.sq_sqrt A.nn
  have hc : c^2=C.m := Real.sq_sqrt C.nn
  have q := complementary x y
  rw [h0,h2,← ha,← hc,← mul_pow] at q
  have bound := le_of_sq_le_sq q (show 0 ≤ a*c by unfold a c; positivity)
  have f0 : 0 ≤ f := repr.symm ▸ norm_nonneg _
  have pair : f ≤ 2*a*c+B.m := by
    rw [repr]
    apply (norm_add_le _ _).trans
    rw [norm_smul,Complex.norm_ofNat,mul_assoc]
    exact add_le_add (by linarith only [bound]) h1
  exact ⟨on_sectors A B C d f a c total f0 ha hc pair,
    improved d A.m B.m C.m f _ a c B.nn total ha hc pair (three A B C)⟩

theorem channel (w l : ℝ) (ch : Chan w l) : Joint w l := by
  obtain ⟨a,b,c,d,U,R,h,q,g,P,Q,X,Y,Z,m,v,y,f,r,ce,J,rho,K,ha,hb,hc,hd,hU,hR,hh,cap,
    n,deg,com,p1,p2,p3,p4,p5,mc,vc,hm,hv,eq,hi,del,even,_⟩ := ch
  exact ⟨m,v,y,hm,hv,eq,hi,del,even,a,b,c,d,U,R,h,q,g,P,Q,X,Y,Z,
    ha,hb,hc.le,hd.le,hU.le,hR,hh,cap,n,deg,com,p1,p2,p3,p4,p5,mc,vc⟩

theorem cap (w l : ℝ) (sp : Axes w l) (ch : Chan w l) :
    w < 1.243 ∧ 58+27*w < 91.561 := by
  obtain ⟨a,b,c,d,e,f,g,h,i,j,P,ab,bc,cd,de,ef,fg,gh,hi,ij,lv,tr,sq,hh,ll,cm,t3,d3⟩ := sp
  subst l
  have u := SharedCap.scalar_cap _ _ _ _ _ _ _ _ _ _ _ _ ⟨ab,bc,cd,de,ef,fg,gh,hi,ij⟩
    tr sq hh ll cm t3 d3 (channel _ _ ch)
  exact ⟨u.1,by linarith only [u.1]⟩

#print axioms transfer
#print axioms channel
#print axioms cap
end SharedJ
