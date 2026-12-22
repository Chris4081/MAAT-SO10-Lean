import Support91
import Rows
noncomputable section
namespace VPositive
open PositiveCap
set_option maxHeartbeats 6500000

-- q is the real H-projection divided by c. s is the real top-space mass fraction.
-- x and y are norms of the two projections of the real Riesz vector.
theorem spectral (q g k t s x y u v : ℝ)
    (eig : k^2-k*t+t^2=1)
    (mass : 1/2 ≤ s) (qp : q ≤ k*s+t*(1-s))
    (sx : x^2 ≤ 1/2) (sy : x^2+y^2 ≤ 3/2)
    (su : u^2=s) (sv : v^2=1-s) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (gg : 0 ≤ g) (gv : g ≤ u*x+v*y) (gap : 1 < q) :
    Common q g := by
  have g2 := pow_le_pow_left₀ gg gv 2
  have gp : g^2 ≤ 3/2 := by
    linarith only [g2,sy,sq_nonneg (u*y-v*x),
      congrArg (fun z : ℝ => z*(x^2+y^2)) (show u^2+v^2=1 by linarith)]
  have pq : 0 < q := by linarith
  have qs := pow_le_pow_left₀ pq.le qp 2
  have ec : q^2 ≤ 4/3*(1-s+s^2) := by
    linarith only [qs,congrArg (fun z : ℝ => z*(1-s+s^2)) eig,
      sq_nonneg ((2*k-t)*(1-s)-(2*t-k)*s)]
  have xy : (2*x*y)^2 ≤ 2 := by
    linarith only [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr sy),
      mul_nonneg (sub_nonneg.mpr sx) (show 0 ≤ 1-x^2 by linarith only [sx])]
  let w := 2*u*v*Real.sqrt (1/2)
  have ss : w^2=2*s*(1-s) := by
    unfold w
    rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2),su,sv]
    ring
  have up : x*y ≤ Real.sqrt (1/2) := by
    by_contra! h
    linarith only [xy,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2),
      mul_pos (sub_pos.mpr h) (show 0 < x*y+Real.sqrt (1/2) by linarith [Real.sqrt_nonneg (1/2)])]
  have z : 2*u*v*(x*y) ≤ w := mul_le_mul_of_nonneg_left up
    (mul_nonneg (mul_nonneg (by norm_num) hu) hv)
  refine ⟨gp,Or.inr ⟨w,by linarith only [ss,ec],?_⟩⟩
  have kx : (u*x+v*y)^2 ≤ 1-s/2+w := by
    linarith only [z,mul_nonneg (sq_nonneg v) (sub_nonneg.mpr sy),
      mul_nonneg (show 0 ≤ 2*s-1 by linarith) (sub_nonneg.mpr sx),
      congrArg (fun z : ℝ => z*x^2) su,congrArg (fun z : ℝ => z*x^2) sv,sv]
  linarith only [ss,g2,kx,mul_nonneg (show 0 ≤ 2*s-1 by linarith)
    (show 0 ≤ 1-s by linarith [sq_nonneg v])]

-- This includes the case where the top positive eigenspace is not isolated.
theorem enter (q k t s : ℝ) (sum : k+t ≤ 2) (ord : t ≤ k)
    (qp : q ≤ k*s+t*(1-s)) (gap : 1 < q) : 1/2 ≤ s := by
  by_contra! h
  linarith only [sum,qp,gap,mul_nonneg (sub_nonneg.mpr ord) (sub_nonneg.mpr h.le)]

-- A shared upper bound on the scalar channel amplitudes.
def Coupled (W L : ℝ) : Prop :=
  ∃ a b c d U R h q g P Q X Y Z m v y f r ce : ℝ,
  0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ 0 ≤ U ∧ 0 ≤ R ∧ 0 ≤ h ∧ h ≤ b ∧
  a+b+c+d+U+R=1 ∧ 4*a+3*b+2*c+d=L ∧ Common q g ∧
  P^2 ≤ 4*a*U ∧ Q^2 ≤ 4*d*h ∧ X^2 ≤ 4*(b-h)*U ∧ Y^2 ≤ 4*b*R ∧
  Z^2 ≤ 4*c*d*g^2 ∧ m ≤ P+Q+q*c ∧ v ≤ X+Y+Z ∧
  0 ≤ m ∧ 0 ≤ v ∧ W=m^2+v^2+y^2 ∧ L ≤ 4 ∧ v^2+2*y^2 ≤ (4-L)^2/4 ∧ W-v^2 ≤ 31/27 ∧
  0 ≤ r ∧ 2*r ≤ d ∧ 2*r^2+f^2 ≤ d^2 ∧ Z^2 ≤ 4*c*(d+r) ∧
  ce^2 ≤ c*(U+R) ∧ y ≤ 2*ce+f ∧ v^2 ≤ (4*(U+R)+6*c)*(b+d)

theorem toJoint (W L : ℝ) (h0 : Coupled W L) : Joint W L := by
  obtain ⟨a,b,c,d,U,R,h,q,g,P,Q,X,Y,Z,m,v,y,f,r,ce,ha,hb,hc,hd,hU,hR,hh,cap,n,l,
    spec,p1,p2,p3,p4,p5,mc,vc,hm,hv,w,hi,del,even,_⟩ := h0
  exact ⟨m,v,y,hm,hv,w,hi,del,even,a,b,c,d,U,R,h,q,g,P,Q,X,Y,Z,ha,hb,hc,hd,hU,hR,
    hh,cap,n,l,spec,p1,p2,p3,p4,p5,mc,vc⟩
#print axioms enter
#print axioms spectral
#print axioms toJoint
end VPositive
