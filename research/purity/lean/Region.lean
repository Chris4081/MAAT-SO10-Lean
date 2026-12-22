import Direction
noncomputable section
namespace Columns
open PositiveCap
set_option maxHeartbeats 6500000

-- Generic Young bound, scaled to avoid division by the projection.
theorem tangent (Z A B t : ℝ) (na : 0 ≤ A) (nb : 0 ≤ B)
    (ht : 0 < t) (h : Z^2 ≤ 4*A*B) : t*Z ≤ t^2*A+B := by
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg t),sq_nonneg (t^2*A-B)]

theorem be (x w X Y : ℝ) (xcap : x ≤ 0.0295) (bes : x+w ≤ 0.212*0.8)
    (hx : X^2 ≤ 4*0.079*x) (hy : Y^2 ≤ 4*0.006*w) :
    X+Y < 0.15453672 := by
  linarith only [hx,hy,bes,xcap,sq_nonneg (X-0.09655),sq_nonneg (Y-0.057986)]

theorem fixed (x w X Y Z j f η v : ℝ) (se : Sectors 0.8 0.14 j f)
    (xcap : x ≤ 0.0295) (bes : x+w ≤ 0.212*0.8)
    (hx : X^2 ≤ 4*0.079*x) (hy : Y^2 ≤ 4*0.006*w)
    (vs : v ≤ X+Y+Z) (eq : 0.32 ≤ 2*η+f) (lo : 0.09 ≤ f)
    (jn : 0 ≤ j) (ce : η^2 ≤ 0.254*0.085)
    (wt : Z^2 ≤ 4*(0.904*j+0.192*0.14)*(0.254-0.096/1.096*η^2/0.085)) :
    Z < 0.425363 ∧ v < 0.5799 := by
  have t := tangent _ _ _ 1.13 (by positivity) (by norm_num; linarith) (by norm_num) wt
  have q := (cloud se (by norm_num)).1
  norm_num at t
  have z : Z < 0.425363 := by linarith only [t,q,lo,eq,sq_nonneg (η-0.115)]
  have b := be x w X Y xcap bes hx hy
  exact ⟨z,by linarith only [z,b,vs]⟩

-- h=eta^2 and u is the signed component of CE in the direction of F^2.
structure Test (L v f j : ℝ) where
  x : ℝ
  w : ℝ
  X : ℝ
  Y : ℝ
  Z : ℝ
  η : ℝ
  u : ℝ
  s : ℝ
  t : ℝ
  b : ℝ
  r : ℝ
  xcap : x ≤ 0.0295
  bes : x+w ≤ 0.212*L
  hx : X^2 ≤ 4*0.079*x
  hy : Y^2 ≤ 4*0.006*w
  vs : v ≤ X+Y+Z
  eq : 0.32 ≤ 2*η+f
  pair : 0.32^2 ≤ 4*η^2+f^2+4*f*u
  jn : 0 ≤ j
  ce : η^2 ≤ 0.254*0.085
  inner : u^2 ≤ η^2
  first : Z^2 ≤ 4*0.254*j
  last : Z^2 ≤ 4*0.14*(2*0.254-η^2/0.085)
  wt : Z^2 ≤ 4*(0.696*j+0.608*0.14)*(0.254-0.304/1.304*η^2/0.085)
  form : 0 ≤ s ∧ s^2+t^2=1 ∧ t^2 ≤ s^2
  mass : f*s ≤ 0.14*b
  proj : r ≤ t^2*b+s^2*(1-b)
  pos : 0 ≤ r
  dir : Z^2 ≤ 4*(j+0.295*0.14*r)*(0.254-0.295/1.295*u^2/0.085)

theorem region {L v f j : ℝ} (se : Sectors L 0.14 j f)
    (h : Test L v f j) (interval : |L-0.8| ≤ 0.003) :
    h.Z < 0.4253 ∧ v < 0.57997 := by
  have m : j+0.35*f ≤ 1.5025*0.14 := by linarith only [support se,interval]
  obtain ⟨x,w,X,Y,Z,η,u,s,t,b,r,xcap,bes,hx,hy,vs,eq,pair,jn,ce,inner,
    first,last,wt,⟨hs,norm,ord⟩,mass,proj,pos,dir⟩ := h
  have z : Z < 0.4253 := by
    by_contra! hz
    have low : 0.0686 ≤ f := by
      by_contra! a
      norm_num at last
      linarith only [last,hz,eq,a,sq_nonneg (Z-0.4253),sq_nonneg (η-0.1257)]
    have high : f ≤ 0.095 := by
      linarith only [hz,m,first,sq_nonneg (Z-0.4253)]
    have mb : 0.49*s ≤ b := by linarith only [mass,mul_le_mul_of_nonneg_right low hs]
    have cr := direction s t b r hs norm ord mb proj
    have w1 := tangent _ _ _ 1.008 (by positivity) (by norm_num; linarith) (by norm_num) wt
    have w2 := tangent _ _ _ 1.045 (by positivity) (by norm_num; linarith) (by norm_num) dir
    norm_num at w1 w2
    linarith only [pair,w1,w2,m,hz,cr,low,high,sq_nonneg (2.57*f-2*u),
      mul_nonneg (sub_nonneg.mpr low) (sub_nonneg.mpr high)]
  have hi := (abs_le.mp interval).2
  exact ⟨z,by linarith only [vs,z,hx,hy,bes,xcap,hi,sq_nonneg (X-0.09655),sq_nonneg (Y-0.05812)]⟩
#print axioms tangent
#print axioms be
#print axioms fixed
#print axioms region
end Columns
