import Mathlib.Tactic
noncomputable section
namespace SharedJ
set_option maxHeartbeats 2600000

def Family (g2 K s : ℝ) : Prop :=
  ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
    (1+p)*g2 ≤ ((1-p)*K+2*p)*(1+p-p*s)

-- u,v: the two parts of C. x,y: the matching parts of star(JF).
theorem interpolate (x y u v s g K : ℝ)
    (base : x^2+y^2 ≤ K) (two : 2*x^2+y^2 ≤ 2)
    (un : u^2+v^2=1) (ce : s ≤ u^2)
    (hg : 0 ≤ g) (gv : g ≤ u*x+v*y) : Family (g^2) K s := by
  intro p hp h1
  have cap : (1+p)*x^2+y^2 ≤ (1-p)*K+2*p := by
    linarith only [mul_le_mul_of_nonneg_left base (sub_nonneg.mpr h1),
      mul_le_mul_of_nonneg_left two hp]
  have lt : 0 ≤ (1-p)*K+2*p := le_trans (by positivity) cap
  have mass : u^2+(1+p)*v^2 ≤ 1+p-p*s := by
    linarith only [un,congrArg (fun z => p*z) un,mul_le_mul_of_nonneg_left ce hp]
  have b := mul_le_mul cap mass (by positivity) lt
  linarith only [b,sq_nonneg (u*y-(1+p)*v*x),mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hg gv 2) (show 0 ≤ 1+p by linarith)]

-- More generally, lambda^2 ≤ mu*(1/2+mu), lambda ≤ 1/6+mu.
theorem slope (d u w t f j x y l r : ℝ)
    (hw : 0 ≤ w) (hd : d=u+w+t) (hx : x^2=u) (hy : y^2=t)
    (pair : f ≤ 2*x*y+w) (prod : j ≤ u+4/3*w+3/2*t)
    (hl : 0 ≤ l) (hr : 0 ≤ r) (lw : l ≤ 1/6+r)
    (ls : l^2 ≤ r*(1/2+r)) : j+l*f ≤ (3/2+r)*d := by
  have q : 2*l*x*y ≤ (1/2+r)*u+r*t := by
    apply le_of_mul_le_mul_left _ (show 0 < 1/2+r by linarith)
    rw [← hx,← hy]
    linarith only [sq_nonneg ((1/2+r)*x-l*y),mul_le_mul_of_nonneg_right ls (sq_nonneg y)]
  rw [hd]
  linarith only [q,prod,mul_le_mul_of_nonneg_left pair hl,mul_le_mul_of_nonneg_right lw hw]

-- One rational member yielding a strictly stronger cap near f/d=0.706.
theorem improved (d u w t f j x y : ℝ)
    (hw : 0 ≤ w) (hd : d=u+w+t) (hx : x^2=u) (hy : y^2=t)
    (pair : f ≤ 2*x*y+w) (prod : j ≤ u+4/3*w+3/2*t) :
    j+f/4 ≤ 1.604*d := by
  linarith only [slope d u w t f j x y (1/4) 0.104 hw hd hx hy pair prod
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]

#print axioms interpolate
#print axioms slope
#print axioms improved
end SharedJ
