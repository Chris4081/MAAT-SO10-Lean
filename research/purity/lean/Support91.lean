import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
noncomputable section
namespace PositiveCap
set_option maxHeartbeats 6500000

-- q is the directional C² quotient, g the normalized CF norm.
def Common (q g : ℝ) : Prop :=
  g^2 ≤ 3/2 ∧ (q ≤ 1 ∨ ∃ w : ℝ, q^2+2*w^2/3 ≤ 4/3 ∧ g^2 ≤ 1/2+w+w^2/2)

def Data (m v L : ℝ) : Prop :=
  ∃ a b c d U R h q g P Q X Y Z : ℝ,
  0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ 0 ≤ U ∧ 0 ≤ R ∧ 0 ≤ h ∧ h ≤ b ∧
  a+b+c+d+U+R=1 ∧ 4*a+3*b+2*c+d=L ∧ Common q g ∧
  P^2 ≤ 4*a*U ∧ Q^2 ≤ 4*d*h ∧ X^2 ≤ 4*(b-h)*U ∧ Y^2 ≤ 4*b*R ∧
  Z^2 ≤ 4*c*d*g^2 ∧ m ≤ P+Q+q*c ∧ v ≤ X+Y+Z

def Joint (W L : ℝ) : Prop :=
  ∃ m v y : ℝ, 0 ≤ m ∧ 0 ≤ v ∧ W=m^2+v^2+y^2 ∧ L ≤ 4 ∧
    v^2+2*y^2 ≤ (4-L)^2/4 ∧ W-v^2 ≤ 31/27 ∧ Data m v L

theorem young (x a b r : ℝ) (ra : 0 ≤ a) (rb : 0 ≤ b) (p : 0 < r)
    (h : x^2 ≤ 4*a*b) : x ≤ r*a+(1/r)*b := by
  by_contra! hh
  have pos := mul_nonneg (one_div_pos.mpr p).le rb
  have t := mul_pos (sub_pos.mpr hh)
    (show 0 < x+(r*a+(1/r)*b) by linarith [mul_nonneg p.le ra,pos])
  have e : r*(1/r)=1 := mul_one_div_cancel (ne_of_gt p)
  linarith only [t,h,sq_nonneg (r*a-(1/r)*b),congrArg (fun u : ℝ => u*a*b) e]

theorem support (m v L D l τ A B E σ : ℝ) (data : Data m v L)
    (d0 : 0 < D) (a0 : 0 < A) (b0 : 0 < B) (e0 : 0 < E) (t0 : 0 ≤ τ)
    (aa : A = D-4*l) (bb : B = D-3*l-τ^2/D)
    (ee : E = D-l-1/B) (ss : σ=τ^2/E) (cond : 1/A+τ^2/B ≤ D)
    (cg : ∀ q g, Common q g → q+σ*g^2 ≤ D-2*l) :
    m+τ*v ≤ D-l*L := by
  obtain ⟨a,b,c,d,U,R,h,q,g,P,Q,X,Y,Z,ha,hb,hc,hd,hu,hr,hh,hb',total,degree,
    common,p,qh,x,y,z,mm,vv⟩ := data
  have pp := young _ _ _ A ha hu a0 p
  have qq := young _ _ _ B hh hd b0 (show Q^2 ≤ 4*h*d by linarith only [qh])
  have xx := young _ _ _ B (sub_nonneg.mpr hb') (mul_nonneg (sq_nonneg τ) hu) b0
    (show (τ*X)^2 ≤ 4*(b-h)*(τ^2*U) by linarith only [mul_le_mul_of_nonneg_left x (sq_nonneg τ)])
  have yy := young _ _ _ D hr (mul_nonneg (sq_nonneg τ) hb) d0
    (show (τ*Y)^2 ≤ 4*R*(τ^2*b) by linarith only [mul_le_mul_of_nonneg_left y (sq_nonneg τ)])
  have zz := young _ _ _ E hd (mul_nonneg (mul_nonneg (sq_nonneg τ) hc) (sq_nonneg g)) e0
    (show (τ*Z)^2 ≤ 4*d*(τ^2*c*g^2) by linarith only [mul_le_mul_of_nonneg_left z (sq_nonneg τ)])
  rw [div_eq_mul_inv] at bb ss
  rw [one_div] at ee
  rw [one_div, div_eq_mul_inv] at cond
  simp only [one_div] at pp qq xx yy zz
  linarith only [pp,qq,xx,yy,zz,mm,mul_le_mul_of_nonneg_left vv t0,
    mul_le_mul_of_nonneg_right cond hu,mul_le_mul_of_nonneg_right (cg q g common) hc,
    congrArg (fun t : ℝ => t*a) aa,congrArg (fun t : ℝ => t*b) bb,
    congrArg (fun t : ℝ => t*d) ee,congrArg (fun t : ℝ => t*c*g^2) ss,
    congrArg (fun t : ℝ => D*t) total,congrArg (fun t : ℝ => l*t) degree]

theorem support1 (m v L : ℝ) (data : Data m v L) :
    m+0.22*v ≤ 1.922-0.34644*L := by
  apply support m v L 1.922 0.34644 0.22 (6703/12500) (20601387/24025000) (210843032543/515034675000) (2266152570/19167548413) data <;> try norm_num
  rintro q g ⟨cap, h | ⟨w,h1,h2⟩⟩
  · linarith only [cap,h]
  · linarith only [h1,h2,sq_nonneg (q-1.136),sq_nonneg (w-(96538099482/382650610843))]

theorem support2 (m v L : ℝ) (data : Data m v L) :
    m+0.4*v ≤ 2.26-0.44424*L := by
  apply support m v L 2.26 0.44424 0.4 (3019/6250) (1209783/1412500) (9802194751/15122287500) (2419566000/9802194751) data <;> try norm_num
  rintro q g ⟨cap, h | ⟨w,h1,h2⟩⟩
  · linarith only [cap,h]
  · linarith only [h1,h2,sq_nonneg (q-1.036),sq_nonneg (w-(3760005564/6042189187))]

theorem finish (W L : ℝ) (low : 2.565 ≤ L) (joint : Joint W L) : W < 56/45 := by
  obtain ⟨m,v,y,hm,hv,block,hi,del,even,data⟩ := joint
  have cap := pow_le_pow_left₀ (show 0 ≤ 4-L by linarith) (show 4-L ≤ 4-2.565 by linarith) 2
  by_cases a : v ≤ 0.30
  · linarith only [even,pow_le_pow_left₀ hv a 2]
  have b : v ≤ 0.72 := by
    by_contra! h
    linarith only [cap,h,del,sq_nonneg y,sq_nonneg (v-0.72)]
  by_cases q : v ≤ 0.52
  · have u := support1 m v L data
    have r := pow_le_pow_left₀ hm (show m ≤ 1.922-0.34644*2.565-0.22*v by linarith) 2
    linarith only [r,cap,del,block,a,q,
      mul_nonneg (show 0 ≤ v-0.30 by linarith) (sub_nonneg.mpr q)]
  · have u := support2 m v L data
    have r := pow_le_pow_left₀ hm (show m ≤ 2.26-0.44424*2.565-0.4*v by linarith) 2
    linarith only [r,cap,del,block,q,b,
      mul_nonneg (show 0 ≤ v-0.52 by linarith) (sub_nonneg.mpr b)]
#print axioms young
#print axioms support
#print axioms support1
#print axioms support2
#print axioms finish
end PositiveCap
