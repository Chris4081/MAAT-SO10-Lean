import Nearby
import Reserve
import Rows
noncomputable section
namespace VPositive
open VZero
set_option maxHeartbeats 4800000

theorem product_bound (b c d e v p q r : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hv : 0 ≤ v) (vv : v ≤ 2*p+2*q)
    (bp : p^2 ≤ b*e) (cq : q^2 ≤ c*(d+r)) (cap : 2*r ≤ d) :
    v^2 ≤ (4*e+6*c)*(b+d) ∧ v^2 ≤ 1.5*(b+c+d+e)^2 := by
  have v2 := pow_le_pow_left₀ hv vv 2
  have q2 : q^2 ≤ 1.5*c*d := by linarith only [cq,mul_le_mul_of_nonneg_left cap hc]
  have z : 2*p*q ≤ e*d+1.5*c*b := by
    by_contra! h
    linarith only [mul_le_mul bp q2 (sq_nonneg q) (mul_nonneg hb he),sq_nonneg (e*d-1.5*c*b),
      mul_pos (sub_pos.mpr h) (show 0 < 2*p*q+(e*d+1.5*c*b) by
        linarith [mul_nonneg he hd,mul_nonneg hc hb])]
  have base : v^2 ≤ (4*e+6*c)*(b+d) := by linarith only [z,bp,q2,v2]
  exact ⟨base,by linarith only [base,mul_nonneg he (add_nonneg hb hd),sq_nonneg (c+e-(b+d))]⟩

def Inputs (W m y v D : ℝ) : Prop :=
  ∃ b c d e : ℝ, Split (m^2+y^2) D b d c ∧ MixMass m y D (b+c+d+e) ∧
  0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ 0 ≤ e ∧ b+2*c+3*d+4*e=4/3+D ∧
  W=m^2+y^2+v^2 ∧ 0 ≤ m ∧ 0 ≤ y ∧ 0 ≤ D ∧
  v^2+2*y^2 ≤ (4/3+D)^2/4 ∧ (31/27 ≤ W → 2.36 < 8/3-D) ∧
  0 ≤ v ∧ ∃ p q r : ℝ, v ≤ 2*p+2*q ∧ p^2 ≤ b*e ∧ q^2 ≤ c*(d+r) ∧ 2*r ≤ d

theorem combine (W m y v D eps : ℝ) (h : Inputs W m y v D)
    (cover : Reserve eps) (hp : 0 < eps) (he : eps ≤ 0.002) (gain : ℝ)
    (gn : gain ≤ 1/320) (gf : gain ≤ 1.65*eps) :
    W-v^2+gain*v^2 ≤ 31/27 := by
  obtain ⟨b,c,d,e,s,mix,hb,hc,hd,he',deg,w,hm,hy,lo,del,big,hv,p,q,r,vv,bp,cq,cap⟩ := h
  obtain ⟨g,f⟩ := product_bound b c d e v p q r hb hc hd he' hv vv bp cq cap
  by_cases sm : D ≤ 1/50
  · have j := (close_near _ _ _ _ _ e v s lo sm he' deg g).2
    linarith only [w,j,mul_le_mul_of_nonneg_right gn (sq_nonneg v)]
  by_cases lw : W < 31/27
  · linarith only [lw,mul_le_mul_of_nonneg_right gn (sq_nonneg v),sq_nonneg v]
  have hi : D ≤ 23/75 := by linarith [big (le_of_not_gt lw)]
  have k := (far eps cover hp he m y D _ v mix hm hy (by linarith) hi del f).2
  linarith only [w,k,mul_le_mul_of_nonneg_right gf (sq_nonneg v)]

theorem cloud (W m y v D p : ℝ) (h : Inputs W m y v D)
    (cover : Reserve 0.00006) (scale : 972*p=58+27*W) :
    W-v^2+v^2/12500 ≤ 31/27 ∧ (91/972 ≤ p → 25000/337473 ≤ v^2) := by
  have q := combine W m y v D _ h cover (by norm_num) (by norm_num)
    (1/12500) (by norm_num) (by norm_num)
  exact ⟨by linarith,fun a => by linarith only [q,scale,a]⟩

theorem stronger (W m y v D p : ℝ) (h : Inputs W m y v D)
    (cover : Reserve 0.002) (scale : 972*p=58+27*W) :
    W-v^2+v^2/320 ≤ 31/27 ∧ 972*p ≤ 89+27*(319/320)*v^2 ∧
    (91/972 ≤ p → 640/8613 ≤ v^2) := by
  have q := combine W m y v D _ h cover (by norm_num) le_rfl
    (1/320) le_rfl (by norm_num)
  exact ⟨by linarith,by linarith,fun a => by linarith only [q,scale,a]⟩
#print axioms product_bound
#print axioms combine
#print axioms cloud
#print axioms stronger
end VPositive
