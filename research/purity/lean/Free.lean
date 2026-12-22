import Exclude
import Support91
noncomputable section
namespace VB
open PositiveCap
set_option maxHeartbeats 4400000
def alpha : ℝ := 1592/837
def beta : ℝ := 1867417/10600000
def tau : ℝ := 151/140
def sigma : ℝ := tau*83/500
def cost (b c d e U h y L : ℝ) :=
  (alpha-beta)*(b-h)+beta*b*L+(1/alpha-1/beta)*U+e/beta+
    tau*((83/100)*(1.7175-0.298*L)+34/100)*d+c/tau+
    (sigma^2*tau*(117/17))*e-sigma*y

-- Loss can be chosen as ce^2/e when e>0 and zero when e=0.
structure Input (b c d e U h y L v : ℝ) where
  x : ℝ
  w : ℝ
  X : ℝ
  Y : ℝ
  Z : ℝ
  f : ℝ
  ce : ℝ
  r : ℝ
  j : ℝ
  loss : ℝ
  pos : 0 ≤ x ∧ 0 ≤ w ∧ 0 ≤ U ∧ U ≤ e ∧ 0 ≤ d ∧ 0 ≤ j ∧ 0 ≤ loss ∧ loss ≤ c
  mass : r^2 ≤ L*(1-L)
  hi : L ≤ 1
  parts : Pieces L (1+r) d j f
  xcap : x ≤ b-h
  bessel : x+w ≤ b*L
  hx : X^2 ≤ 4*U*x
  hy : Y^2 ≤ 4*(e-U)*w
  ceMass : ce^2 ≤ e*loss
  ycap : y ≤ 2*ce+f
  zcap : Z^2 ≤ 4*((83/100)*j+(34/100)*d)*(c-(17/117)*loss)
  sum : v ≤ X+Y+Z

theorem fromFamily (c d e ce j Z : ℝ) (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (fam : SharedJ.Family (Z^2/(4*c*d)) (j/d) (ce^2/(c*e))) :
    Z^2 ≤ 4*((83/100)*j+(34/100)*d)*(c-(17/117)*(ce^2/e)) := by
  have hh := fam (17/100) (by norm_num) (by norm_num)
  field_simp at hh ⊢
  linarith only [hh]

theorem free {b c d e U h y L v : ℝ} (a : Input b c d e U h y L v) :
    v ≤ cost b c d e U h y L := by
  obtain ⟨x,w,X,Y,Z,f,ce,r,j,loss,⟨xx,ww,uu,ee,dd,jj,ll,cc⟩,mass,hi,parts,xcap,bessel,hx,hy,ceM,ycap,zcap,vs⟩ := a
  have px := young X x U alpha xx uu (by unfold alpha; norm_num) (by linarith only [hx])
  have py := young Y w (e-U) beta ww (sub_nonneg.mpr ee) (by unfold beta; norm_num) (by linarith only [hy])
  have pz := young Z ((83/100)*j+(34/100)*d) (c-(17/117)*loss) tau
    (by positivity) (by linarith) (by unfold tau; norm_num) zcap
  have pc := young (2*ce) loss e (17/117/tau/sigma) ll (uu.trans ee)
    (by unfold sigma tau; norm_num) (by linarith only [ceM])
  have roof := support parts _ _ (by norm_num) (line L r mass hi)
  unfold cost
  unfold sigma tau alpha beta at *
  norm_num at px py pz pc ⊢
  linarith only [vs,px,py,pz,pc,xcap,bessel,ycap,roof]

-- Lambda cancels identically at the 4B block masses.
theorem region (U h y L v : ℝ) (a : Input 0.212 0.254 0.14 0.085 U h y L v) :
    v+(15312171971/8872200000)*(h-0.19)+(15312171971/2972927864)*(U-0.0796)
      +(12533/70000)*(y-0.32) < 0.57550 := by
  have q := free a
  unfold cost sigma tau alpha beta at q
  norm_num at q
  linarith only [q]

theorem forbidden (U h y L v : ℝ) (a : Input 0.212 0.254 0.14 0.085 U h y L v)
    (hy : 0.32 ≤ y) (hv : 0.58 ≤ v) :
    (0.0796 ≤ U → h < 0.187393) ∧ (0.19 ≤ h → U < 0.078727) := by
  have q := region _ _ _ _ _ a
  constructor <;> intro t <;> linarith only [q,t,hy,hv]
#print axioms fromFamily
#print axioms free
#print axioms region
#print axioms forbidden
end VB
