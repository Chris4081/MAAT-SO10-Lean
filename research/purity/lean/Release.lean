import TopSpace
noncomputable section
namespace Polar
set_option maxHeartbeats 5500000

theorem floorQ (q P Q : ℝ) (ae : P^2 ≤ 4*0.309*0.079) (bf : Q^2 ≤ 4*0.14*0.171)
    (h : 0.886 ≤ P+Q+0.254*q) : 1.0396 ≤ q := by
  linarith only [ae,bf,h,sq_nonneg (P-0.31248),sq_nonneg (Q-0.30945)]

theorem ellipse (L r : ℝ) (h : r^2 ≤ L*(1-L)) :
    0.231*0.212*(L-0.5)+0.096*r ≤ 0.053885 := by
  have sq : (0.231*0.212*(L-0.5)+0.096*r)^2 ≤ (0.053885:ℝ)^2 := by
    linarith only [h,sq_nonneg (0.096*(L-0.5)-0.231*0.212*r)]
  exact le_of_sq_le_sq sq (by norm_num)

-- Here J = j/d. No f, CE component, pair strengths or sector masses are fixed.
theorem cut (q U u v x y J Z : ℝ) (top : Top q U (x^2)) (lo : 1.0396 ≤ q)
    (hu : u^2=U) (hv : v^2=1-U) (norm : x^2+y^2 ≤ J)
    (zz : Z ≤ 2*Real.sqrt (0.254*0.14)*(u*x+v*y)) :
    Z ≤ 0.096*J+0.144*0.4597664+0.03556*(0.746/0.24+0.254/0.096) := by
  obtain ⟨low,hx⟩ := trade top lo
  let c := Real.sqrt (0.254*0.14)
  have hc : c^2=0.03556 := by unfold c; rw [Real.sq_sqrt (by norm_num)]; norm_num
  have h (a b t : ℝ) (ht : 0 < t) : t*(2*c*(a*b)) ≤ t^2*b^2+0.03556*a^2 := by
    linarith only [sq_nonneg (t*b-c*a),congrArg (fun z => z*a^2) hc]
  change Z ≤ 2*c*(u*x+v*y) at zz
  linarith only [zz,h u x 0.24 (by norm_num),h v y 0.096 (by norm_num),hu,hv,low,norm,hx]

structure Data (V : ℝ) where
  q : ℝ
  P : ℝ
  Q : ℝ
  U : ℝ
  u : ℝ
  v : ℝ
  x : ℝ
  y : ℝ
  J : ℝ
  Z : ℝ
  X : ℝ
  Y : ℝ
  b : ℝ
  w : ℝ
  L : ℝ
  r : ℝ
  ae : P^2 ≤ 4*0.309*0.079
  bf : Q^2 ≤ 4*0.14*0.171
  mc : 0.886 ≤ P+Q+0.254*q
  top : Top q U (x^2)
  hu : u^2=U
  hv : v^2=1-U
  norm : x^2+y^2 ≤ J
  zz : Z ≤ 2*Real.sqrt (0.254*0.14)*(u*x+v*y)
  rho : r^2 ≤ L*(1-L)
  lim : J ≤ 1+r
  bx : b ≤ 0.041
  bes : b+w ≤ 0.212*L
  hh : X^2 ≤ 4*0.079*b
  yy : Y^2 ≤ 4*0.006*w
  vs : V ≤ X+Y+Z

theorem free {V : ℝ} (a : Data V) : V < 0.57553 := by
  obtain ⟨q,P,Q,U,u,v,x,y,J,Z,X,Y,b,w,L,r,ae,bf,mc,top,hu,hv,norm,zz,rho,lim,bx,bes,hh,yy,vs⟩ := a
  have hz := cut q U u v x y J Z top (floorQ q P Q ae bf mc) hu hv norm zz
  linarith only [hz,ellipse L r rho,lim,bx,bes,hh,yy,vs,
    sq_nonneg (X-2*0.079/1.388),sq_nonneg (Y-2*0.006/0.231)]

theorem score {V : ℝ} (a : Data V) (pos : 0 ≤ V) :
    58+27*(0.886^2+V^2+0.32^2) < 90.904 := by
  linarith only [pow_le_pow_left₀ pos (free a).le 2]

#print axioms floorQ
#print axioms ellipse
#print axioms cut
#print axioms free
#print axioms score
end Polar
