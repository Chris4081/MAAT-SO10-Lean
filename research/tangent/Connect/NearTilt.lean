import Better.Result

/- Quantitative scalar transfer in the narrow regime.
   The signed odd-mass difference has unequal margins in the dual tilt. -/
noncomputable section
namespace Connect
set_option maxHeartbeats 6500000

theorem nearPrice {a b c d e t v m : ℝ} (b0 : 0 ≤ b) (d0 : 0 ≤ d)
    (t0 : 0 ≤ t) (v2 : v^2 ≤ 0.000144) (m0 : 0 ≤ m)
    (total : a+b+c+d+e=1) (bal : e = a-1/3+(t+b-d)/2)
    (top : 12*m^2 ≤ (10/3+t)^2)
    (near : (10/3+t)^2/12 - m^2 ≤ 0.000011 + v^2/2)
    (charge : Real.sqrt 12*m + 2.13*v^2 + 0.82*(a-3*e)^2 + 0.1315*b - 0.1284*d ≤
      10/3+t+(e/2.8685 + b/5 + c*(0.501/0.945))*(2.13*v)^2) :
    0.555*(1.063*v^2+0.57*(a-3*e)^2+0.1314*b-0.1284*d-0.0003*t) ≤
      (10/3+t)^2/12 - m^2 := by
  let r := a-3*e
  let k : ℝ := 2.13^2*(0.501/0.945-0.5/2.8685)
  have cut : 2.13^2*(e/2.8685+b/5+c*(0.501/0.945)) ≤ 1.066+k*r+2.01*t+0.52*b := by
    unfold r k
    ring_nf
    linarith only [bal,total,t0,b0,d0]
  have z := sq_nonneg v
  have mix : k*r*v^2 ≤ 0.25*r^2 + 0.001*v^2 := by
    have q := sq_nonneg (r - k/0.5*v^2)
    unfold k at q ⊢
    linarith only [q,mul_le_mul_of_nonneg_right v2 z,z]
  have tilted : 1.063*v^2+0.57*r^2+0.1314*b-0.1284*d-0.0003*t ≤
      10/3+t-Real.sqrt 12*m := by
    change Real.sqrt 12*m + 2.13*v^2 + 0.82*r^2 + 0.1315*b - 0.1284*d ≤ _ at charge
    linarith only [mul_le_mul_of_nonneg_right cut z,charge,mix,
      mul_le_mul_of_nonneg_left v2 b0,mul_le_mul_of_nonneg_left v2 t0,b0,t0]
  have root : (Real.sqrt 12*m)^2 = 12*m^2 := by rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 12)]
  have big : 3.33 ≤ Real.sqrt 12*m := by
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) m0)
    linarith only [root,near,t0,sq_nonneg t,v2]
  have nn : 0 ≤ 10/3+t-Real.sqrt 12*m := by
    apply sub_nonneg.mpr
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [top,root]
  have f : 12*0.555 ≤ 10/3+t+Real.sqrt 12*m := by linarith only [big,t0]
  change 0.555*(1.063*v^2+0.57*r^2+0.1314*b-0.1284*d-0.0003*t) ≤ _
  linarith only [root,tilted,mul_le_mul_of_nonneg_right f nn]

theorem nearSigned {a b d e t : ℝ} (b0 : 0 ≤ b) (d0 : 0 ≤ d)
    (t0 : 0 ≤ t) (odd : t+b+d ≤ 0.00044)
    (bal : e = a-1/3+(t+b-d)/2) :
    (8/3+64/45+0.8)*(a-1/2)^2 + 4/3*a*(b-d+t) - 2/3*t ≤
      2.8*(a-3*e)^2 + 0.669*b - 0.664*d + 0.0015*t := by
  let r := a-3*e
  let q := b-d+t
  have e1 : a-1/2 = -r/2-3*q/4 := by unfold r q;linarith only [bal]
  have h : (8/3+64/45+0.8)*(a-1/2)^2 + 4/3*a*(b-d+t) - 2/3*t =
      (55/45)*r^2 + 3*r*q + 1.75*q^2 + (2/3)*(b-d) := by
    have a1 : a = 1/2-r/2-3*q/4 := by linarith only [e1]
    change _ + 4/3*a*q - _ = _
    rw [e1]
    linear_combination 4/3*q*a1
  have q2 : q^2 ≤ 0.00044*(t+b+d) := by
    unfold q
    linarith only [mul_le_mul_of_nonneg_right odd (add_nonneg (add_nonneg t0 b0) d0),
      mul_nonneg (add_nonneg t0 b0) d0]
  rw [h]
  change _ ≤ 2.8*r^2 + 0.669*b - 0.664*d + 0.0015*t
  linarith only [q2,sq_nonneg (r-q),sq_nonneg r,b0,d0,t0]

theorem nearPay {a b d e t v F G D W E : ℝ}
    (t0 : 0 ≤ t) (small : t ≤ 0.000012)
    (s : (8/3+64/45+0.8)*(a-1/2)^2 + 4/3*a*(b-d+t) - 2/3*t ≤
      2.8*(a-3*e)^2 + 0.669*b - 0.664*d + 0.0015*t)
    (b0 : 0 ≤ b) (d0 : 0 ≤ d)
    (cost : 0.555*(1.063*v^2+0.57*(a-3*e)^2+0.1314*b-0.1284*d-0.0003*t) ≤ F)
    (proj : F ≤ G+v^2/2)
    (link : G = 31/27 + 8*t/9 + 5*t^2/24 - W)
    (dist : D = 8/9*t) (challenge : 31/27 ≤ W)
    (pay : E ≤ 31/27-W+t^2/30+2*t/9+(8/3+64/45)*(a-1/2)^2+
      4/3*a*(b-d+t)+v^2-0.4*F) : E + 0.8*(a-1/2)^2 ≤ 9.82*D := by
  have h : E + 0.8*(a-1/2)^2 ≤ 9.8*G+0.004*t := by
    linarith only [s,link,cost,proj,pay,b0,d0,sq_nonneg (a-3*e),sq_nonneg v,sq_nonneg t,t0]
  linarith only [h,link,dist,challenge,mul_le_mul_of_nonneg_right small t0,t0]

end Connect
#check Connect.nearPrice
#print axioms Connect.nearPrice
#check Connect.nearSigned
#print axioms Connect.nearSigned
#check Connect.nearPay
#print axioms Connect.nearPay
