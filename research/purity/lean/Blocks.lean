import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic
noncomputable section
namespace SharedR
set_option maxHeartbeats 8000000

theorem young (X Y Z : ℝ) (x : 0 ≤ X) (y : 0 ≤ Y) (h : Z^2 ≤ 4*X*Y) :
    Z ≤ X+Y := by
  by_contra! bad
  linarith only [h,sq_nonneg (X-Y),mul_pos (sub_pos.mpr bad)
    (show 0 < Z+(X+Y) by linarith)]

-- The same z restricts h and the contribution from C^2.
theorem blend (z b c d h q t β G C E τ : ℝ)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hh : 0 ≤ h)
    (hmax : h ≤ (1-z)*b) (bound1 : q^2 ≤ 4*d*h) (bound2 : t^2 ≤ 6*c*d)
    (z1 : z ≤ 1/3) (gb : β ≤ G) (yp : 0 < G-β*z) (cp : 0 ≤ C)
    (ep : 0 ≤ E*(G-β*z)-(1-z))
    (cond : 3*τ^2*(G-β*z) ≤ 2*C*(E*(G-β*z)-(1-z))) :
    q+τ*t ≤ G*b-β*(b-h)+C*c+E*d := by
  let w := 1-z
  let y := G-β*z
  have hw : 0 < w := by unfold w; linarith
  have hy : 0 < y := yp
  have wy := mul_pos hw hy
  have uq : w*y*q ≤ y^2*h+w^2*d := by
    apply young _ _ _ (mul_nonneg (sq_nonneg y) hh) (mul_nonneg (sq_nonneg w) hd)
    linarith only [mul_nonneg (sq_nonneg (w*y)) (sub_nonneg.mpr bound1)]
  have uh : y^2*h ≤ w*y*(G*b-β*(b-h)) := by
    have s := mul_nonneg (mul_nonneg hy.le (sub_nonneg.mpr gb)) (sub_nonneg.mpr hmax)
    unfold w y
    unfold y at s
    linarith only [s]
  have ut : y*τ*t ≤ y*C*c+(E*y-w)*d := by
    apply young _ _ _ (mul_nonneg (mul_nonneg hy.le cp) hc) (mul_nonneg ep hd)
    have k : 3*τ^2*y ≤ 2*C*(E*y-w) := cond
    linarith only [mul_nonneg (sq_nonneg (y*τ)) (sub_nonneg.mpr bound2),
      mul_nonneg (mul_nonneg hy.le (mul_nonneg hc hd)) (sub_nonneg.mpr k)]
  by_contra! bad
  linarith only [uq,uh,mul_nonneg hw.le (sub_nonneg.mpr ut),mul_pos wy (sub_pos.mpr bad)]

-- Characteristic polynomial of the 3 by 3 complementary-pair block.
theorem pair_root (l n x y k z : ℝ) (hl : 0 ≤ l) (hn : 0 ≤ n)
    (hz : z ≤ 1/3) (el : l^2=z) (en : n^2=4-3*z)
    (mass : x^2+y^2+z=1) (root : k^3-k=2*x*y*l) :
    1 ≤ (l+n)/2 ∧ k ≤ (l+n)/2 := by
  have lu : l ≤ 1 := by linarith only [el,hz,sq_nonneg (l-1)]
  have big : 1 ≤ (l+n)/2 := by
    by_contra! h
    linarith only [el,en,mul_nonneg hl (sub_nonneg.mpr lu),
      mul_pos (show 0 < 2-l-n by linarith) (show 0 < 2-l+n by linarith)]
  refine ⟨big,?_⟩
  let a := (l+n)/2
  have A : 1 ≤ a := big
  have aux : a^2-a*l=1-z := by unfold a; linarith only [el,en]
  have B : a^3-a=l*(1-z) := by
    have H := congrArg (fun q : ℝ => (a+l)*q) aux
    have K := congrArg (fun q : ℝ => a*q) el
    dsimp only at H K
    linarith only [H,K]
  change k ≤ a
  by_contra! bad
  have c : 0 < k^2+k*a+a^2-1 := by
    linarith only [bad,A,sq_nonneg (k-1),sq_nonneg (a-1),
      mul_nonneg (show 0 ≤ k by linarith) (show 0 ≤ a by linarith)]
  have J := congrArg (fun q : ℝ => l*q) mass
  dsimp only at J
  linarith only [J,B,root,mul_nonneg hl (sq_nonneg (x-y)),mul_pos (sub_pos.mpr bad) c]

#print axioms pair_root

def Blocks (m v L : ℝ) : Prop :=
  ∃ a b c d U R h z l n x y k p q r s t : ℝ,
  0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ 0 ≤ U ∧ 0 ≤ R ∧
  a+b+c+d+U+R=1 ∧ L=4*a+3*b+2*c+d ∧
  0 ≤ h ∧ h ≤ (1-z)*b ∧ 0 ≤ z ∧ z ≤ 1/3 ∧ l^2=z ∧ n^2=4-3*z ∧
  0 ≤ l ∧ 0 ≤ n ∧ x^2+y^2+z=1 ∧ k^3-k=2*x*y*l ∧
  p^2 ≤ 4*a*U ∧ q^2 ≤ 4*d*h ∧ r^2 ≤ 4*(b-h)*U ∧ s^2 ≤ 4*b*R ∧ t^2 ≤ 6*c*d ∧
  m ≤ p+q+k*c ∧ v ≤ r+s+t

#print axioms young
#print axioms blend
-- Generated supports

theorem support1 (m v L : ℝ) (b0 : Blocks m v L) :
    m+41/200*v ≤ 9923/5000-72803/200000*L := by
  obtain ⟨a,b,c,d,U,R,h,z,l,n,x,y,k,p,q,r,s,t,ha,hb,hc,hd,hU,hR,tot,deg,hh,hzmax,
    hz,hz1,el,en,hl,hn,mass,root,pp,qq,rr,ss,tt,m0,v0⟩ := b0
  have bh : 0 ≤ b-h := by linarith only [hzmax,mul_nonneg hz hb]
  have cap := (pair_root l n x y k z hl hn hz1 el en mass root).2
  have tan : k ≤ 39790*z/346351 + 818884191/729160000 := by
    linarith only [cap,el,en,sq_nonneg (l-19/40),sq_nonneg (n-18229/10000)]
  have pq := blend z b c d h q t (44423787/97880968) (1729339653/1984600000) (486781951/3645800000 - 39790*z/346351) (324117/200000) (41/200)
    hc hd hh hzmax qq tt hz1 (by linarith only) (by linarith only [hz1])
    (by linarith only [hz1]) (by linarith only [hz,hz1])
    (by linarith only [hz,hz1,mul_nonneg hz (sub_nonneg.mpr hz1)])
  have pa : p ≤ 26427/50000*a+50000/26427*U := by
    apply young _ _ _ (by linarith only [ha]) (by linarith only [hU])
    linarith only [pp]
  have rb : 41/200*r ≤ 44423787/97880968*(b-h)+12235121/132135000*U := by
    apply young _ _ _ (by linarith only [bh]) (by linarith only [hU])
    linarith only [rr]
  have sb : 41/200*s ≤ 1681/79384*b+9923/5000*R := by
    apply young _ _ _ (by linarith only [hb]) (by linarith only [hR])
    linarith only [ss]
  linarith only [tot,deg,pa,rb,sb,pq,m0,v0,mul_nonneg hc (sub_nonneg.mpr tan)]
#print axioms support1

theorem support2 (m v L : ℝ) (b0 : Blocks m v L) :
    m+17/50*v ≤ 4529/2000-445489/1000000*L := by
  obtain ⟨a,b,c,d,U,R,h,z,l,n,x,y,k,p,q,r,s,t,ha,hb,hc,hd,hU,hR,tot,deg,hh,hzmax,
    hz,hz1,el,en,hl,hn,mass,root,pp,qq,rr,ss,tt,m0,v0⟩ := b0
  have bh : 0 ≤ b-h := by linarith only [hzmax,mul_nonneg hz hb]
  have cap := (pair_root l n x y k z hl hn hz1 el en mass root).2
  have tan : k ≤ 798000*z/5560817 + 51357169/45982500 := by
    linarith only [cap,el,en,sq_nonneg (l-907/2000),sq_nonneg (n-18393/10000)]
  have pq := blend z b c d h q t (34863804/57950555) (3971861457/4529000000) (2360161273/9196500000 - 798000*z/5560817) (1819011/1000000) (17/50)
    hc hd hh hzmax qq tt hz1 (by linarith only) (by linarith only [hz1])
    (by linarith only [hz1]) (by linarith only [hz,hz1])
    (by linarith only [hz,hz1,sq_nonneg (z-21857336052773635929755573/111421986532449642000000000)])
  have pa : p ≤ 30159/62500*a+62500/30159*U := by
    apply young _ _ _ (by linarith only [ha]) (by linarith only [hU])
    linarith only [pp]
  have rb : 17/50*r ≤ 34863804/57950555*(b-h)+11590111/60318000*U := by
    apply young _ _ _ (by linarith only [bh]) (by linarith only [hU])
    linarith only [rr]
  have sb : 17/50*s ≤ 1156/22645*b+4529/2000*R := by
    apply young _ _ _ (by linarith only [hb]) (by linarith only [hR])
    linarith only [ss]
  linarith only [tot,deg,pa,rb,sb,pq,m0,v0,mul_nonneg hc (sub_nonneg.mpr tan)]
#print axioms support2
end SharedR
