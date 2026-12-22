import Closure
noncomputable section
namespace VPositive
open VZero
set_option maxHeartbeats 6000000

-- The finite rational cover in certificate.py checks sufficient endpoint tests for
-- this universal statement. The numerical certificate is an explicit hypothesis here.
def Reserve (eps : ℝ) : Prop :=
  ∀ D t z s theta : ℝ, 1/50 ≤ D → D ≤ 23/75 → 0 ≤ t → t^2=8/9*D-5/12*D^2 →
  0 ≤ z → z ≤ 1/3 → 0 ≤ s → s ≤ 1 → 0 ≤ theta → theta ≤ 33/50 →
  ∃ i j L K rho A sig : ℝ,
  i ≤ theta ∧ theta ≤ j ∧ i < j ∧ 0 ≤ L ∧ 31/27*L^2 ≤ K^2 ∧
  K^2*(1+i^2) ≤ 31/27*(1+L*i)^2 ∧ K^2*(1+j^2) ≤ 31/27*(1+L*j)^2 ∧
  0 ≤ rho ∧ 0 < A ∧ K ≤ 1.30 ∧ A+sig*(4/3+D) ≤ K+rho*t ∧
  (∀ q w l T : ℝ, EvenCone s z q w l T →
    s*q+L*w*l+rho*T+(1-s)/A+eps ≤ A+(4-2*s)*sig) ∧
  (∀ r u x f J : ℝ, 0 ≤ r → r ≤ 1 → OddCone r z u x f J →
    u*x+L*f+rho*J+eps ≤ A+(3-2*r)*sig)

def MixMass (m y D N : ℝ) : Prop :=
  ∃ a b c d e t z s r q w l T u x f J : ℝ,
  b+c+d+e=N ∧ 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ 0 ≤ e ∧
  a+b+c+d+e=1 ∧ 4*a+3*b+2*c+d=8/3-D ∧
  0 ≤ t ∧ t^2=8/9*D-5/12*D^2 ∧ 0 ≤ z ∧ z ≤ 1/3 ∧
  0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ r ∧ r ≤ 1 ∧
  s*(c+e)=c ∧ r*(b+d)=b ∧ EvenCone s z q w l T ∧ OddCone r z u x f J ∧
  (∀ A : ℝ, 0 < A → m ≤ A*a+e/A+(c+e)*s*q+(b+d)*u*x) ∧
  y ≤ (c+e)*w*l+(b+d)*f ∧ t ≤ (c+e)*T+(b+d)*J

theorem slope_pos (m y W D : ℝ) (hm : 0 ≤ m) (hy : 0 ≤ y)
    (block : W=m^2+y^2) (hw : 31/27-0.004 ≤ W)
    (d0 : 0 ≤ D) (d1 : D ≤ 23/75) (del : 2*y^2 ≤ (4/3+D)^2/4) :
    0 < m ∧ 0 ≤ y/m ∧ y/m ≤ 33/50 := by
  have cap := pow_le_pow_left₀ (show 0 ≤ 4/3+D by linarith) (show 4/3+D ≤ 4/3+23/75 by linarith) 2
  have p : 0 < m := by by_contra! h; rw [le_antisymm h hm] at block; linarith
  refine ⟨p,div_nonneg hy hm,(div_le_iff₀ p).mpr ?_⟩
  by_contra! bad
  linarith only [block,hw,cap,del,
    mul_pos (sub_pos.mpr bad) (show 0 < y+33/50*m by linarith)]

-- The angular lower bound is an endpoint check for a concave quadratic if
-- l^2 ≤ cap^2/(31/27). The two affine endpoint tests are evaluated separately.
theorem angular_pos (m y l K i j : ℝ) (hm : 0 < m)
    (lo : i ≤ y/m) (hi : y/m ≤ j) (ij : i < j)
    (conc : 31/27*l^2 ≤ K^2)
    (a : K^2*(1+i^2) ≤ 31/27*(1+l*i)^2)
    (b : K^2*(1+j^2) ≤ 31/27*(1+l*j)^2) : K^2*(m^2+y^2) ≤ 31/27*(m+l*y)^2 := by
  have u := sub_nonneg.mpr ((le_div_iff₀ hm).mp lo)
  have v := sub_nonneg.mpr ((div_le_iff₀ hm).mp hi)
  have mid : K^2*(m^2+y^2) ≤ 31/27*(m+l*y)^2 := by
    by_contra! bad
    linarith only [mul_pos (sub_pos.mpr ij) (sub_pos.mpr bad),
      mul_nonneg (mul_nonneg u v) (mul_nonneg (sub_pos.mpr ij).le (sub_nonneg.mpr conc)),
      mul_le_mul_of_nonneg_left a (mul_nonneg hm.le v),
      mul_le_mul_of_nonneg_left b (mul_nonneg hm.le u)]

  exact mid

theorem radial (m y L K eps N : ℝ) (hm : 0 < m) (hy : 0 ≤ y)
    (hl : 0 ≤ L) (hp : 0 < eps) (he : eps ≤ 0.002) (hn : 0 ≤ N) (hn1 : N ≤ 1)
    (hk : K ≤ 1.30) (ang : K^2*(m^2+y^2) ≤ 31/27*(m+L*y)^2)
    (bd : m+L*y+eps*N ≤ K) :
    m^2+y^2+1.7*eps*N ≤ 31/27 := by
  have x := mul_nonneg hp.le hn
  have u := mul_le_mul he hn1 hn (by norm_num)
  have p : 0 < m+L*y := by linarith [mul_nonneg hl hy]
  have sub : m+L*y ≤ K*(1-0.76*(eps*N)) := by
    linarith only [bd,mul_le_mul_of_nonneg_right hk x,x]
  have z := pow_le_pow_left₀ p.le sub 2
  have w : m^2+y^2 ≤ 31/27*(1-0.76*(eps*N))^2 := by
    by_contra! bad
    linarith only [ang,z,mul_pos (pow_pos (show 0 < K by linarith only [bd,p,x]) 2)
      (sub_pos.mpr bad)]
  linarith only [w,x,mul_nonneg x (sub_nonneg.mpr u)]

theorem from_cover (eps : ℝ) (cover : Reserve eps) (hp0 : 0 < eps) (he0 : eps ≤ 0.002)
    (m y D N : ℝ) (mix : MixMass m y D N)
    (lo : 1/50 ≤ D) (hi : D ≤ 23/75) (hm : 0 < m) (hy : 0 ≤ y)
    (angle : y/m ≤ 33/50) :
    m^2+y^2+1.7*eps*N ≤ 31/27 := by
  obtain ⟨a,b,c,d,e,t,z,s,r,q,w,l,T,u,x,f,J,hn,ha,hb,hc,hd,he,tot,deg,ht,tt,hz,hZ,
    hs,hS,hr,hR,cs,br,even,odd,mm,yy,ts⟩ := mix
  obtain ⟨i,j,L,K,rho,A,sig,li,lj,ij,hL,conc,ai,aj,hp,hA,hE,sl,E,O⟩ :=
    cover D t z s (y/m) lo hi ht tt hz hZ hs hS (div_nonneg hy hm.le) angle
  have ang := angular_pos m y L K i j hm li lj ij conc ai aj
  have et := mul_le_mul_of_nonneg_left (E q w l T even) (add_nonneg hc he)
  have ot := mul_le_mul_of_nonneg_left (O r u x f J hr hR odd) (add_nonneg hb hd)
  have div : (c+e)*((1-s)/A)=e/A := by rw [← mul_div_assoc]; congr 1; linarith only [cs]

  apply radial m y L K eps N hm hy hL hp0 he0 (by linarith) (by linarith) hE ang
  have ev : A*a+e/A+(c+e)*(s*q+L*w*l+rho*T)+eps*(c+e) ≤
      A*a+(A+2*sig)*c+(A+4*sig)*e := by
    linarith only [et,div,congrArg (fun x : ℝ => sig*x) cs]
  have ov : (b+d)*(u*x+L*f+rho*J)+eps*(b+d) ≤ (A+sig)*b+(A+3*sig)*d := by
    linarith only [ot,congrArg (fun x : ℝ => sig*x) br]
  linarith only [ev,ov,mm A hA,mul_le_mul_of_nonneg_left yy hL,
    mul_le_mul_of_nonneg_left ts hp,sl,congrArg (fun x : ℝ => A*x) tot,
    congrArg (fun x : ℝ => sig*x) tot,congrArg (fun x : ℝ => sig*x) deg,
    congrArg (fun x : ℝ => eps*x) hn]

theorem far (eps : ℝ) (cover : Reserve eps) (hp : 0 < eps) (he : eps ≤ 0.002)
    (m y D N v : ℝ) (mix : MixMass m y D N) (hm : 0 ≤ m) (hy : 0 ≤ y)
    (lo : 1/50 ≤ D) (hi : D ≤ 23/75) (del : v^2+2*y^2 ≤ (4/3+D)^2/4)
    (amp : v^2 ≤ 1.5*N^2) : m^2+y^2+1.7*eps*N ≤ 31/27 ∧
    m^2+y^2+1.65*eps*v^2 ≤ 31/27 := by
  have nn : 0 ≤ N ∧ N ≤ 1 := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,n,a,b,c,d,e,t,_⟩ := mix
    constructor <;> linarith only [n,a,b,c,d,e,t]
  have bound : v^2 ≤ 1.02*N := by
    have cap := pow_le_pow_left₀ (show 0 ≤ 4/3+D by linarith) (show 4/3+D ≤ 4/3+23/75 by linarith) 2
    have up : v^2 ≤ 0.6724 := by linarith [sq_nonneg y]
    by_contra! bad
    linarith only [mul_lt_mul_of_pos_right bad (show 0 < v^2+1.02*N by linarith [nn.1]),
      mul_le_mul up amp (sq_nonneg v) (by norm_num),sq_nonneg N]
  have p : m^2+y^2+1.7*eps*N ≤ 31/27 := by
    by_cases h : m^2+y^2 < 31/27-0.004
    · linarith only [h,mul_le_mul he nn.2 nn.1 (by norm_num)]
    obtain ⟨a,_,ang⟩ := slope_pos m y _ D hm hy rfl (le_of_not_gt h) (by linarith) hi
      (by linarith [sq_nonneg v])
    exact from_cover eps cover hp he m y D N mix lo hi a hy ang
  exact ⟨p,by linarith only [p,mul_le_mul_of_nonneg_left bound hp.le,mul_nonneg hp.le nn.1]⟩

#print axioms slope_pos
#print axioms angular_pos
#print axioms radial
#print axioms from_cover
#print axioms far
end VPositive
