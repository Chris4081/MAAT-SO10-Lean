import Orbit89.Stability

/- The signed b - d term in the price identity must retain its sign.
   Charge it to the tilted support for the *same* sector masses. -/
noncomputable section
namespace Better
set_option maxHeartbeats 5600000

theorem lower_cost {a b c d e t v m : ℝ} (b0 : 0 ≤ b) (d0 : 0 ≤ d)
    (t0 : 0 ≤ t) (v2 : v^2 ≤ 0.0064) (m0 : 0 ≤ m)
    (total : a+b+c+d+e=1) (bal : e = a-1/3+(t+b-d)/2)
    (top : 12*m^2 ≤ (10/3+t)^2)
    (near : (10/3+t)^2/12 - m^2 ≤ 0.000371 + v^2/2)
    (charge : Real.sqrt 12*m + 2*v^2 + 0.82*(a-3*e)^2 + 0.10*b - 0.078*d ≤
      10/3+t+(e/2.90 + b/5 + c*(0.52/0.94))*(2*v)^2) :
    0.553*(1.018*v^2+0.54*(a-3*e)^2+0.097*b-0.078*d-0.012*t) ≤
      (10/3+t)^2/12 - m^2 := by
  let r := a-3*e
  let k : ℝ := 4*(0.52/0.94-0.5/2.90)
  have cut : 4*(e/2.90+b/5+c*(0.52/0.94)) ≤ 0.968+k*r+1.87*t+0.46*b := by
    unfold r k
    ring_nf
    linarith only [bal,total,t0,b0,d0]
  have z := sq_nonneg v
  have mix : k*r*v^2 ≤ 0.28*r^2 + 0.014*v^2 := by
    have q := sq_nonneg (r - k/0.56*v^2)
    unfold k at q ⊢
    linarith only [q,mul_le_mul_of_nonneg_right v2 z,z]
  have tilted : 1.018*v^2+0.54*r^2+0.097*b-0.078*d-0.012*t ≤
      10/3+t-Real.sqrt 12*m := by
    change Real.sqrt 12*m + 2*v^2 + 0.82*r^2 + 0.10*b - 0.078*d ≤ _ at charge
    linarith only [mul_le_mul_of_nonneg_right cut z,charge,mix,
      mul_le_mul_of_nonneg_left v2 b0,mul_le_mul_of_nonneg_left v2 t0,b0,t0]
  have root : (Real.sqrt 12*m)^2 = 12*m^2 := by rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 12)]
  have big : 3.32 ≤ Real.sqrt 12*m := by
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) m0)
    linarith only [root,near,t0,sq_nonneg t,v2]
  have nn : 0 ≤ 10/3+t-Real.sqrt 12*m := by
    apply sub_nonneg.mpr
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [top,root]
  have f : 12*0.553 ≤ 10/3+t+Real.sqrt 12*m := by linarith only [big,t0]
  change 0.553*(1.018*v^2+0.54*r^2+0.097*b-0.078*d-0.012*t) ≤ _
  linarith only [root,tilted,mul_le_mul_of_nonneg_right f nn]

theorem signed_error {a b d e t : ℝ} (b0 : 0 ≤ b) (d0 : 0 ≤ d)
    (t0 : 0 ≤ t) (small : t ≤ 0.01235) (odd : b+d ≤ 0.0154)
    (bal : e = a-1/3+(t+b-d)/2) :
    (8/3+64/45+0.8)*(a-1/2)^2 + 4/3*a*(b-d+t) - 2/3*t ≤
      3.95*(a-3*e)^2 + 0.714*b - 0.619*d + 0.23*t := by
  let r := a-3*e
  let q := b-d+t
  have e1 : a-1/2 = -r/2-3*q/4 := by unfold r q;linarith only [bal]
  have h : (8/3+64/45+0.8)*(a-1/2)^2 + 4/3*a*(b-d+t) - 2/3*t =
      (55/45)*r^2 + 3*r*q + 1.75*q^2 + (2/3)*(b-d) := by
    have a1 : a = 1/2-r/2-3*q/4 := by linarith only [e1]
    change _ + 4/3*a*q - _ = _
    rw [e1]
    linear_combination 4/3*q*a1
  have bounded : (b-d)^2 ≤ 0.0154*(b+d) := by
    linarith only [mul_le_mul_of_nonneg_right odd (add_nonneg b0 d0),mul_nonneg b0 d0]
  have q2 : q^2 ≤ 0.018*(b+d) + 7*t^2 := by
    unfold q
    linarith only [bounded,sq_nonneg (b-d-6*t),b0,d0]
  rw [h]
  change _ ≤ 3.95*r^2 + 0.714*b - 0.619*d + 0.23*t
  linarith only [q2,sq_nonneg (2.7*r-1.5*q),sq_nonneg r,mul_le_mul_of_nonneg_right small t0,b0,d0,t0]

theorem sharper_error {a b d e t v F G B W E : ℝ}
    (t0 : 0 ≤ t) (small : t ≤ 0.01235)
    (s : (8/3+64/45+0.8)*(a-1/2)^2 + 4/3*a*(b-d+t) - 2/3*t ≤
      3.95*(a-3*e)^2 + 0.714*b - 0.619*d + 0.23*t)
    (b0 : 0 ≤ b) (d0 : 0 ≤ d)
    (cost : 0.553*(1.018*v^2+0.54*(a-3*e)^2+0.097*b-0.078*d-0.012*t) ≤ F)
    (proj : F ≤ G+v^2/2) (g0 : 0 ≤ G)
    (link : G = 31/27 + 8*t/9 + 5*t^2/24 - W)
    (budget : B = 27*(31/27-W)+(224/9)*t)
    (pay : E ≤ 31/27-W+t^2/30+2*t/9+(8/3+64/45)*(a-1/2)^2+
      4/3*a*(b-d+t)+v^2-0.4*F) : E + 0.8*(a-1/2)^2 ≤ 0.52*B := by
  have h : E + 0.8*(a-1/2)^2 ≤ 14*G+0.4*t := by
    linarith only [s,link,cost,proj,pay,b0,d0,sq_nonneg (a-3*e),sq_nonneg v,sq_nonneg t,t0]
  linarith only [h,link,budget,mul_le_mul_of_nonneg_right small t0,t0,g0]

end Better
#check Better.lower_cost
#print axioms Better.lower_cost
#check Better.signed_error
#print axioms Better.signed_error
#check Better.sharper_error
#print axioms Better.sharper_error
