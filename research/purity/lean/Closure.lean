import Dual
noncomputable section
namespace VZero
set_option maxHeartbeats 5500000

-- Normalized variables on each of the two mass simplices.
def EvenCone (s z q w l T : ℝ) : Prop :=
  ∃ K h G : ℝ, 0 < K ∧ K^2=(2-z+Real.sqrt (z*(4-3*z)))/2 ∧
  0 ≤ q ∧ q ≤ K ∧ 0 ≤ h ∧ h^2=4/3-q^2 ∧
  0 ≤ w ∧ w^2=4*s*(1-s) ∧ 0 ≤ l ∧ 0 ≤ G ∧ l^2+G^2=1 ∧
  0 ≤ T ∧ T^2 ≤ s^2*(1-q^2/K^2)+(|2*s-1| * h+2*(1-s)*G)^2

def OddCone (r z u x f J : ℝ) : Prop :=
  ∃ v : ℝ, 0 ≤ u ∧ u^2=4*(1-z) ∧ 0 ≤ x ∧ x^2 ≤ r*(1-r) ∧
  0 ≤ f ∧ 0 ≤ v ∧ v^2+f^2=(1-r)^2 ∧ 0 ≤ J ∧
  J^2 ≤ 3/4-r*(1-r)-2*x^2+(Real.sqrt (5/6)*r+Real.sqrt (3/2)*v)^2

-- The finite rational cover in certificate.py checks sufficient endpoint tests for
-- this universal statement. The numerical certificate is an explicit hypothesis here.
def Cover : Prop :=
  ∀ D t z s theta : ℝ, 1/50 ≤ D → D ≤ 23/75 → 0 ≤ t → t^2=8/9*D-5/12*D^2 →
  0 ≤ z → z ≤ 1/3 → 0 ≤ s → s ≤ 1 → 0 ≤ theta → theta ≤ 33/50 →
  ∃ i j L K rho A sig eps : ℝ,
  i ≤ theta ∧ theta ≤ j ∧ i < j ∧ 0 ≤ L ∧ 31/27*L^2 ≤ K^2 ∧
  K^2*(1+i^2) ≤ 31/27*(1+L*i)^2 ∧ K^2*(1+j^2) ≤ 31/27*(1+L*j)^2 ∧
  0 ≤ rho ∧ 0 < A ∧ 0 < eps ∧ A+sig*(4/3+D) ≤ K+rho*t ∧
  (∀ q w l T : ℝ, EvenCone s z q w l T →
    s*q+L*w*l+rho*T+(1-s)/A+eps ≤ A+(4-2*s)*sig) ∧
  (∀ r u x f J : ℝ, 0 ≤ r → r ≤ 1 → OddCone r z u x f J →
    u*x+L*f+rho*J+eps ≤ A+(3-2*r)*sig)

def Mixture (m y D : ℝ) : Prop :=
  ∃ a b c d e t z s r q w l T u x f J : ℝ,
  0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ 0 ≤ e ∧
  a+b+c+d+e=1 ∧ 4*a+3*b+2*c+d=8/3-D ∧
  0 ≤ t ∧ t^2=8/9*D-5/12*D^2 ∧ 0 ≤ z ∧ z ≤ 1/3 ∧
  0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ r ∧ r ≤ 1 ∧
  s*(c+e)=c ∧ r*(b+d)=b ∧ EvenCone s z q w l T ∧ OddCone r z u x f J ∧
  (∀ A : ℝ, 0 < A → m ≤ A*a+e/A+(c+e)*s*q+(b+d)*u*x) ∧
  y ≤ (c+e)*w*l+(b+d)*f ∧ t ≤ (c+e)*T+(b+d)*J

theorem transfer_cover (cover : Cover) (m y D : ℝ) (mix : Mixture m y D)
    (lo : 1/50 ≤ D) (hi : D ≤ 23/75) (hm : 0 < m) (hy : 0 ≤ y)
    (angle : y/m ≤ 33/50) (hw : 31/27 ≤ m^2+y^2) : False := by
  obtain ⟨a,b,c,d,e,t,z,s,r,q,w,l,T,u,x,f,J,ha,hb,hc,hd,he,tot,deg,ht,tt,hz,hZ,
    hs,hS,hr,hR,cs,br,even,odd,mm,yy,ts⟩ := mix
  obtain ⟨i,j,L,K,rho,A,sig,eps,li,lj,ij,hL,conc,ai,aj,hp,hA,hE,sl,E,O⟩ :=
    cover D t z s (y/m) lo hi ht tt hz hZ hs hS (div_nonneg hy hm.le) angle
  have ang := angular m y L K i j hm hy hL hw li lj ij conc ai aj
  have et := mul_le_mul_of_nonneg_left (E q w l T even) (add_nonneg hc he)
  have ot := mul_le_mul_of_nonneg_left (O r u x f J hr hR odd) (add_nonneg hb hd)
  have div : (c+e)*((1-s)/A)=e/A := by rw [← mul_div_assoc]; congr 1; linarith only [cs]
  apply close_supports m y D
  refine ⟨a,b,c,d,e,t,rho,L,K,A,sig,eps,A*a+e/A+(c+e)*(s*q+L*w*l+rho*T),
    (b+d)*(u*x+L*f+rho*J),ha,ht,hp,hA,hE,tot,deg,ang,sl,?_,?_,?_,?_⟩
  · linarith only [mm A hA,mul_le_mul_of_nonneg_left yy hL,mul_le_mul_of_nonneg_left ts hp]
  · linarith only [et,div,congrArg (fun x : ℝ => sig*x) cs]
  · linarith only [ot,congrArg (fun x : ℝ => sig*x) br]
  · linarith only [deg,lo,hb,hc,hd]

theorem zero_all (cover : Cover) (W D m y M V R p b d c : ℝ) (s : Split W D b d c)
    (large : 31/27 ≤ W → 2.36 < 8/3-D) (mix : Mixture m y D)
    (block : W=m^2+y^2) (hm : 0 ≤ m) (hy : 0 ≤ y)
    (del : 2*y^2 ≤ (4/3+D)^2/4)
    (identity : 12*(W-31/27)=16*D-(M+6*V+6*R)) (scale : 972*p=58+27*W) :
    16*D ≤ M+6*V+6*R ∧ p ≤ 89/972 ∧ (1/50 ≤ D → W < 31/27) := by
  have strict : 1/50 ≤ D → W < 31/27 := by
    intro lo
    by_contra! bad
    have ub : D ≤ 23/75 := by linarith [large bad]
    obtain ⟨h,i,j⟩ := slope m y W D hm hy block bad (by linarith) ub del
    exact transfer_cover cover m y D mix lo ub h hy j (by linarith only [block,bad])
  have cap : W ≤ 31/27 := by
    by_cases sm : D ≤ 0.02
    · exact scope_bound _ _ _ _ _ s large (.inr sm)
    exact (strict (by linarith)).le
  exact ⟨by linarith only [identity,cap],by linarith only [scale,cap],strict⟩
#print axioms transfer_cover
#print axioms zero_all
end VZero
