import Fifth
import Free
noncomputable section
namespace VB
open SharedJ SharedJ.Refined SharedR PositiveCap
set_option maxHeartbeats 6500000

theorem combinedCap (W L I : ℝ) (axes : Axes W L I) (hyp : Combined W L I) :
    W < 1.2425 ∧ 58+27*W < 91.5475 := by
  obtain ⟨a,b,c,d,e,f,g,h,i,j,P,ab,bc,cd,de,ef,fg,gh,hi,ij,lv,_,tr,sq,hh,ll,cm,t3,d3⟩ := axes
  subst L
  obtain ⟨a',b',c',d',U,R,h',q',g',P',Q',X,Y,Z,m,v,y,ff,rr,ce,J,rho,K,ha,hb,hc,hd,hU,hR,hh',cap,
    n,deg,com,p1,p2,p3,p4,p5,mc,vc,hm,hv,eq,hi',del,even,_⟩ := hyp
  have jo : Joint W (a+b+c+d) :=
    ⟨m,v,y,hm,hv,eq,hi',del,even,a',b',c',d',U,R,h',q',g',P',Q',X,Y,Z,
    ha,hb,hc.le,hd.le,hU.le,hR,hh',cap,n,deg,com,p1,p2,p3,p4,p5,mc,vc⟩
  have u := FreshCap.scalar_cap _ _ _ _ _ _ _ _ _ _ _ _ ⟨ab,bc,cd,de,ef,fg,gh,hi,ij⟩
    tr sq hh ll cm t3 d3 jo
  exact ⟨u.1,by linarith only [u.1]⟩

-- Scalar masses of the 0 and 2 sectors in the ratio 9:64.
def fifthParts : Pieces 0.8 (1+0.4) 0.14 (0.14*1.325) 0.09 := by
  let t := Real.sqrt (0.14/73)
  have st : t^2=0.14/73 := Real.sq_sqrt (by norm_num)
  refine ⟨3*t,8*t,0,0,1,1,0,0,by norm_num,by norm_num,?_,by norm_num,by norm_num,?_,?_,by norm_num,by norm_num⟩ <;>
    linarith only [st]

def fifthInput : Input 0.212 0.254 0.14 0.085 0.079 0.1825 0.32 0.8 0.58 := by
  refine ⟨0.096^2/(4*0.079),0.057^2/(4*0.006),0.096,0.057,0.427,0.09,0.115,0.4,0.14*1.325,
    0.115^2/0.085,by norm_num,by norm_num,by norm_num,fifthParts,by norm_num,by norm_num,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩

theorem separation : (91:ℝ) < 58+27*1.223796 ∧ 58+27*(1.223796:ℝ) < 91.5475 ∧
    Nonempty (Input 0.212 0.254 0.14 0.085 0.079 0.1825 0.32 0.8 0.58) ∧
    (∀ L, IsEmpty (Input 0.212 0.254 0.14 0.085 0.0796 0.19 0.32 L 0.58)) := by
  exact ⟨fifth.2.2.1,(combinedCap _ _ _ fifth.1 fifth.2.1).2,⟨fifthInput⟩,
    fun _ => ⟨fun s => by linarith only [region _ _ _ _ _ s]⟩⟩
#print axioms combinedCap
#print axioms fifthParts
#print axioms fifthInput
#print axioms separation
end VB
