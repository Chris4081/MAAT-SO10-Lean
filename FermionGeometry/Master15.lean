import FermionGeometry.Balance15
noncomputable section
namespace High15
set_option maxHeartbeats 8200000
-- A sufficient scalar interface. No fixed masses and no condition on K.
def I (b c d e : ℝ) := 0.48^2*b+2*0.897^2*c+3*d+4*0.65^2*e
def top (a b d e K : ℝ) :=
  max (0.89295*4000/349*a) (1.65547*2.0688)*e+
  max (0.89295*1600/109*d) 1.65547*b + 17859/5429*K^2
def fc (c d e L : ℝ) :=
  0.65461*4*d*c*cap L + c*max 0 (1.93716*e-0.65461*4*d*0.57522)
def be (b e L : ℝ) :=
  3.0894/2.0688*(2.0688*e+L*b-1.65547*2.0688*10000/123576)^2
def bound (a b c d e K L : ℝ) :=
  1.56*(I b c d e)^2/8 + top a b d e K + be b e L + fc c d e L

structure Data (a b c d e K L m r z y η : ℝ) : Prop where
  na : 0 ≤ a
  nd : 0 ≤ d
  mn : 0 ≤ m
  yn : 0 ≤ y
  lo : 0.5 ≤ L
  hi : L ≤ 1
  cost : ∃ U R x P Q u w p q : ℝ, e=U+R ∧
    u^2=U ∧ w^2=R ∧ p^2=x ∧ q^2 ≤ L*b-x ∧ r^2 ≤ 4*(u*p+w*q)^2 ∧
    x ≤ b ∧ P^2 ≤ 4*a*U ∧ Q^2 ≤ 4*d*(b-x) ∧ m ≤ P+Q+K
  mixed : ∃ ρ i j f g : ℝ, ρ^2=L*(1-L) ∧
    i^2+j^2 ≤ 1+ρ ∧ 2*i^2+j^2 ≤ 2 ∧
    f^2+g^2=c ∧ η^2 ≤ e*f^2 ∧ z^2 ≤ 4*d*(i*f+j*g)^2
  del : ∃ y' : ℝ, (0.312*r+0.897*z)^2+2*y'^2 ≤ (I b c d e)^2/4 ∧
    y ≤ y'+0.8339*η

variable {a b c d e K L m r z y η : ℝ}
variable (data : Data a b c d e K L m r z y η)
include data

theorem outer : 0.65461*z^2+1.93716*η^2 ≤ fc c d e L := by
  obtain ⟨ρ,i,j,f,g,eq,hi,hj,mass,hη,hz⟩ := data.mixed
  obtain ⟨hn,t⟩ := poly data.lo data.hi eq
  have det : cap L*i^2+(cap L-0.57522)*j^2 ≤ (cap L-0.57522)*cap L := by
    linarith only [t,hj,mul_le_mul_of_nonneg_left hi (show 0 ≤ cap L-2*0.57522 by linarith)]
  have w := two_costs data.nd (by linarith) (by linarith) hz det
  let k := 1.93716*e-0.65461*4*d*0.57522
  have h : f^2*k ≤ c*max 0 k :=
    (mul_le_mul_of_nonneg_left (le_max_right 0 k) (sq_nonneg f)).trans
      (mul_le_mul_of_nonneg_right (show f^2 ≤ c by linarith [sq_nonneg g]) (le_max_left 0 k))
  unfold k at h
  unfold fc
  linarith only [hη,w,h,congrArg (fun x => d*cap L*x) mass]

theorem inner : m^2+3.0894*r^2 ≤ top a b d e K + be b e L := by
  obtain ⟨U,R,x,P,Q,u,w,p,q,re,uu,ww,pp,qq,rw',xb,pm,qm,tot⟩ := data.cost
  have bcap := be_cost re uu ww pp qq rw'
  have mc := m_cost data.mn tot
  let A := 0.89295*4000/349*a
  let B := 0.89295*1600/109*d
  let s := x+2.0688*R
  have ea : A*U+1.65547*2.0688*R ≤ max A (1.65547*2.0688)*e := by
    rw [re,mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (by linarith only [uu,sq_nonneg u])) (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (by linarith only [ww,sq_nonneg w]))
  have eb : B*(b-x)+1.65547*x ≤ max B 1.65547*b := by
    linarith only [mul_le_mul_of_nonneg_right (le_max_left B 1.65547) (sub_nonneg.mpr xb),
      mul_le_mul_of_nonneg_right (le_max_right B 1.65547) (show 0 ≤ x by linarith only [pp,sq_nonneg p])]
  have t : m^2+1.65547*s ≤ top a b d e K := by
    unfold A at ea
    unfold B at eb
    unfold top s
    linarith only [mc,ea,eb,pm,qm]
  have rcap : 3.0894*r^2-1.65547*s ≤ be b e L := by
    unfold be s
    linarith only [bcap,sq_nonneg (2*(x+2.0688*R)-
      (2.0688*e+L*b-1.65547*2.0688*10000/123576))]
  linarith only [t,rcap]

theorem master : m^2+(r+z)^2+y^2 ≤ bound a b c d e K L := by
  obtain ⟨y',s,t⟩ := data.del
  unfold bound
  linarith only [scaled data.yn s t,inner data,outer data]

theorem necessary {p₂ : ℝ} (score : 972*p₂ = 58+27*(m^2+(r+z)^2+y^2))
    (big : 91 ≤ 972*p₂) :
    11/9 ≤ bound a b c d e K L := by
  linarith only [score,big,master data]

end High15
