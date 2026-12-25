import Connect.RadiusRows

/- t = r/r*, k = γ/r*, α and β below already include the factor r.
   The data still have to be identified on the nearest-unitary chart.
   The three projected matrix tests and two completed squares are made
   explicit to avoid assuming the final bound as an input. -/
noncomputable section
namespace Connect
set_option maxHeartbeats 6000000

def radiusH (d : RadiusRow) (Q M A K : ℝ) :=
  Q-d.θ*M+d.p*A+radiusQ d*K

def radiusL (d : RadiusRow) (J τ : ℝ) :=
  36*d.l*J+2*d.μ*(9-d.θ)*(τ-8/5)

def radiusChecks (d : RadiusRow) (t k η Q M A K J τ α β s w : ℝ) :=
  0 ≤ radiusL d J τ + radiusCost d ∧
  radiusH d Q M A K ≤ d.a+d.b*η^2 ∧
  radiusH d Q M A K+radiusL d J τ/8 ≤ d.f+d.g*η^2 ∧
  0 ≤ d.p*A+(324/d.p)*(t^2/8)*w-36*α + d.p*d.l^2*(t^2/8)*(31/27)
       + 2*d.p*d.l*(k*η*t)/8 + 36*d.l*(t^2/8)*J ∧
  0 ≤ radiusQ d*K + (9-d.θ)^2/radiusQ d*(t^2/8)*(s-8/5) - 2*(9-d.θ)*β
       + radiusQ d*d.μ^2*(t^2/8)*(64/135) - 4*radiusQ d*d.μ*(k*η*t)/8
       + 2*d.μ*(9-d.θ)*(t^2/8)*(τ-8/5)

theorem radius_shift {d : RadiusRow} {t k η Q M A K J τ α β s w Z : ℝ}
    (valid : radiusValid d)
    (level0 : 4*k*η/t+M+2*β+(t^2/8)*(s-56/27) = 0)
    (energy0 : Z = Q+36*α+18*β+(t^2/8)*(9*w+9*s-29))
    (affine : w ≤ 3-3/4*s)
    (checks : radiusChecks d t k η Q M A K J τ α β s w) :
    radiusData d t k η Z := by
  obtain ⟨c,l,h,sx,sr⟩ := checks
  obtain ⟨_,_,_,_,_,p,_,cancel,_,_⟩ := valid
  refine ⟨_,_,c,l,h,?_⟩
  have hw := mul_le_mul_of_nonneg_left affine
    (show 0 ≤ (9+324/d.p)*(t^2/8) by positivity)
  rw [energy0]
  unfold radiusH radiusL radiusShift radiusCost
  linear_combination sx + sr + hw + d.θ * level0 + ((s-8/5)*t^2/8) * cancel

theorem radius_transfer {t k η Q M A K J τ α β s w Z P score : ℝ}
    (pos : 0 < t) (k0 : 0 ≤ k) (k2 : k^2 = 2560/729)
    (overlap : P*(1+t^2/8) = 1) (near : 8/9 ≤ P)
    (eta : η^2 ≤ 1) (level0 : 4*k*η/t+M+2*β+(t^2/8)*(s-56/27) = 0)
    (energy0 : Z = Q+36*α+18*β+(t^2/8)*(9*w+9*s-29))
    (score0 : score-89 = 3*P*(1-P)*Z)
    (affine : w ≤ 3-3/4*s)
    (checks : ∀ d ∈ radiusRows, d.lo ≤ η → η ≤ d.hi →
      radiusChecks d t k η Q M A K J τ α β s w) :
    score < 89-3/10*P*(1-P) := by
  have kl : 1.8739 ≤ k := le_of_sq_le_sq (by linarith only [k2]) k0
  have ku : k ≤ 1.874 := le_of_sq_le_sq (by linarith only [k2]) (by norm_num)
  have pl : 0 < P := by linarith only [near]
  have lt : P < 1 := by linarith only [overlap,mul_pos pl (pow_pos pos 2)]
  have t1 : t ≤ 1 := le_of_sq_le_sq (by
    linarith only [overlap,near,mul_le_mul_of_nonneg_right near (sq_nonneg t)]) (by norm_num)
  have lo : -1 ≤ η := by linarith only [eta,sq_nonneg (η+1)]
  have hi : η ≤ 1 := by linarith only [eta,sq_nonneg (η-1)]
  obtain ⟨d,mem,v,l,h⟩ := radius_select _ lo hi
  have result := radius_row v pos t1 kl ku l h
    (radius_shift v level0 energy0 affine (checks d mem l h))
  linarith only [score0,mul_lt_mul_of_pos_left result (mul_pos pl (sub_pos.mpr lt))]

end Connect
#check Connect.radius_shift
#print axioms Connect.radius_shift
#check Connect.radius_transfer
#print axioms Connect.radius_transfer
