import BridgeCheck.Rows
import BridgeCheck.Bounds
noncomputable section
namespace MAAT.Bridge
set_option maxHeartbeats 3200000
def R (x y : ℝ) := (Real.sqrt x - Real.sqrt y)^2
def proposed (a e o c p t : ℝ) :=
  o+R a (1/2)+R e (1/6)+R p (1/3)+(c-p)+2*Real.sqrt (e/6)*t

lemma directed {a b d e δ V : ℝ} {l : Frame3} {s : Central}
    (h : Inputs a b (mass s) d e δ V)
    (link : 0.56*loss l s ≤ V) :
    angle l ≤ 0.014 ∧ 0.278 ≤ retained s ∧ mass s-retained s ≤ 0.006 ∧
    1.04*(mass s-retained s)+0.36*angle l ≤ 1.22*V := by
  have v := window h
  obtain ⟨co,_,fine⟩ := joint l s
  obtain ⟨_,_,p,r⟩ := signs l s
  have t := (shape l).1
  have sm : angle l ≤ 0.014 := by
    by_contra! e
    linarith only [mul_le_mul_of_nonneg_right e.le p,co,link,v.small,v.lower,r]
  have z := fine sm
  have w : mass s-retained s ≤ 0.006 := by linarith only [z,link,v.small,mul_nonneg t p]
  have lo : 0.278 ≤ retained s := by linarith only [v.lower,w]
  exact ⟨sm,lo,w,by linarith only [z,link,r,t,mul_le_mul_of_nonneg_left lo t]⟩

lemma sqrt_cost {a x k u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : u^2 ≤ a)
    (hx : v^2 ≤ x) (hk : 0 ≤ k) (p : 1 ≤ k*(u+v)^2) :
    R a x ≤ k*(a-x)^2 := by
  have az : 0 ≤ a := (sq_nonneg _).trans ha
  have xz : 0 ≤ x := (sq_nonneg _).trans hx
  have ua : u ≤ Real.sqrt a := (Real.le_sqrt hu az).mpr ha
  have vx : v ≤ Real.sqrt x := (Real.le_sqrt hv xz).mpr hx
  have hp := p.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (add_nonneg hu hv) (add_le_add ua vx) 2) hk)
  have f := mul_le_mul_of_nonneg_right hp (sq_nonneg (Real.sqrt a-Real.sqrt x))
  rw [one_mul,mul_assoc,← mul_pow,show (Real.sqrt a+Real.sqrt x)*(Real.sqrt a-Real.sqrt x)
      =a-x by rw [← sq_sub_sq,Real.sq_sqrt az,Real.sq_sqrt xz]] at f
  exact f

lemma root_window {a e p : ℝ} (ha : 0.472 ≤ a) (he : 0.14 ≤ e) (hp : 0.278 ≤ p) :
    R a (1/2) ≤ 0.53*(a-1/2)^2 ∧ R e (1/6) ≤ 1.65*(e-1/6)^2 ∧
    R p (1/3) ≤ 0.83*(p-1/3)^2 := by
  refine ⟨sqrt_cost (u:=0.686) (v:=0.707) ?_ ?_ ?_ ?_ ?_ ?_,
    sqrt_cost (u:=0.374) (v:=0.408) ?_ ?_ ?_ ?_ ?_ ?_,
    sqrt_cost (u:=0.526) (v:=0.577) ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> norm_num <;> linarith

lemma three_roots {a b c d e δ V p : ℝ} (h : Inputs a b c d e δ V) (hp : 0.278 ≤ p)
    (le : p ≤ c) (gap : c-p ≤ 0.006) :
    R a (1/2)+R e (1/6)+R p (1/3) ≤
    1.6*(c-1/3)^2 + 0.003*budget δ (b+d)+0.04*(c-p) := by
  have w := window h
  obtain ⟨u,v,z⟩ := root_window w.A w.E hp
  have small := h.near
  let D := budget δ (b+d)
  let y := c-1/3
  have b0 : 0 ≤ D := by unfold D budget; linarith only [h.hb,h.hd,h.hδ]
  have g : D^2 ≤ 0.01*D := by linarith only [mul_le_mul_of_nonneg_right small b0]
  have yz (f : ℝ) (l : -D/8 ≤ f+y/2) (m : f+y/2 ≤ D/8) :
      f^2 ≤ 2/7*y^2 + D^2/8 := by
    linarith only [mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr m),
      sq_nonneg (7*f+4*y)]
  have i : (a-1/2)^2 ≤ 2/7*y^2 + D^2/8 := by
    apply yz <;> unfold D budget y <;> linarith only [h.mass,h.occ,h.hb,h.hd,h.hδ]
  have j : (e-1/6)^2 ≤ 2/7*y^2 + D^2/8 := by
    apply yz <;> unfold D budget y <;> linarith only [h.mass,h.occ,h.hb,h.hd,h.hδ]
  have k : (p-1/3)^2 ≤ 8/7*y^2+8*0.006*(c-p) := by
    unfold y
    linarith only [mul_le_mul_of_nonneg_right gap (sub_nonneg.mpr le),
      sq_nonneg (7*(p-1/3)-8*(c-1/3))]
  change _ ≤ 1.6*y^2+0.003*D+0.04*(c-p)
  linarith only [u,v,z,i,j,k,b0,g,le,sq_nonneg y]

theorem distance {a b d e δ V : ℝ} {l : Frame3} {s : Central}
    (h : Inputs a b (mass s) d e δ V) (link : 0.56*loss l s ≤ V) :
    proposed a e (b+d) (mass s) (retained s) (angle l) ≤ 0.60*budget δ (b+d) := by
  obtain ⟨_,hp,hg,hs⟩ := directed h link
  have w := window h
  have r := three_roots h hp (signs l s).2.2.2 hg
  have t : 2*Real.sqrt (e/6) ≤ 0.36 := by
    have u := Real.sq_sqrt (show 0 ≤ e/6 by linarith only [h.he])
    by_contra! x
    linarith only [u,w.E',x,sq_nonneg (Real.sqrt (e/6)-0.18)]
  unfold proposed budget
  unfold budget at r
  linarith only [mul_le_mul_of_nonneg_right t (shape l).1,r,hs,h.hb,h.hd,h.hδ,w.loss,
    sq_nonneg (mass s-1/3)]

theorem comparison {D B : ℝ} (h : D ≤ 0.60*B) (small : B ≤ 0.01) :
    (144:ℝ)/145 < (1-D/2)^2 := by
  linarith only [h,small,sq_nonneg (D-0.006)]
end MAAT.Bridge
#print axioms MAAT.Bridge.directed
#print axioms MAAT.Bridge.distance
#print axioms MAAT.Bridge.comparison
