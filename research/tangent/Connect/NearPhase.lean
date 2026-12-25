import Better.Result

/- A second phase rotation controls the imaginary direction which is most
expensive when undoing the shrink. The same three overlaps must obey Bessel. -/
noncomputable section
namespace Connect
open Paper16 Purity16 Orbit16 Orbit89 DeletionFock16 PairLift Better Finset
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6500000

theorem phaseGain (g u v : ℂ)
    (b : 2*‖g‖^2+3*‖u‖^2+6*‖v‖^2 ≤ 1) :
    ∃ t : ℂ, ‖t‖ = 1 ∧
      (g+u+v).re + 0.6*(g.im-v.im)^2 ≤ ‖g+t*u+t^2*v‖ := by
  let z := g + conj v
  obtain ⟨a,ha,e⟩ := best_phase z
  let t := conj a
  have ht : ‖t‖ = 1 := (Complex.norm_conj a).trans ha
  have q : a*t=1 := by rw [show t = conj a from rfl,Complex.mul_conj',ha]; norm_num
  have r : a*(g+t*u+t^2*v) = a*g + u + t*v := by
    linear_combination (u+t*v)*q
  have p : (a*(g+t*u+t^2*v)).re = ‖z‖+u.re := by
    have j := congrArg Complex.re e
    rw [r]
    simp only [z,t,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.conj_re,
      Complex.conj_im,Complex.ofReal_re] at j ⊢
    linarith only [j]
  have hi : ‖z‖ ≤ 5/6 := by
    have cap : (‖g‖+‖v‖)^2 ≤ (5/6:ℝ)^2 := by
      linarith only [b,sq_nonneg ‖u‖,sq_nonneg (‖g‖-3*‖v‖)]
    apply le_trans (norm_add_le _ _)
    rw [Complex.norm_conj]
    exact le_of_sq_le_sq cap (by norm_num)
  have eq : ‖z‖^2 = z.re^2+z.im^2 := by rw [Complex.sq_norm,Complex.normSq_apply];ring
  have bd : z.re+0.6*z.im^2 ≤ ‖z‖ := by
    have hi' : ‖z‖+z.re ≤ 5/3 := by linarith only [hi,Complex.re_le_norm z]
    linarith only [eq,mul_le_mul_of_nonneg_right hi' (sub_nonneg.mpr (Complex.re_le_norm z))]
  have hh := Complex.re_le_norm (a*(g+t*u+t^2*v))
  rw [p,norm_mul,ha,one_mul] at hh
  refine ⟨t,ht,?_⟩
  simp only [z,Complex.add_re,Complex.add_im,Complex.conj_re,Complex.conj_im] at bd ⊢
  linarith only [bd,hh]

theorem nearScalar {x y z p d R D C H : ℝ} (p0 : 0 ≤ p) (pos : 0 ≤ D)
    (w1 : 4*(x^2+y^2)+9*z^2 ≤ 1-p^2)
    (w2 : 1-p^2 ≤ R*D + 16/5*(x^2+y^2))
    (top : (2*((x+p/2)^2+y^2)-1/2)^2 ≤ 8*D)
    (gain : d ≤ 2*(1-p)-1.2*(4/3*y-z)^2)
    (range : 5*R*D ≤ 0.18)
    (squared : 25*R^2*D ≤ H)
    (budget : (5*R-2.4*R)+0.28*H+1.92*(2*(8+H/4)*100/324) ≤ C) :
    d ≤ C*D := by
  let w := 1-p^2
  have w0 : 0 ≤ w := by unfold w;linarith only [w1,sq_nonneg x,sq_nonneg y,sq_nonneg z]
  have w5 : w ≤ 5*R*D := by unfold w;linarith only [w1,w2,sq_nonneg z]
  have p1 : p ≤ 1 := le_of_sq_le_sq (by unfold w at w0;linarith only [w0]) (by norm_num)
  have pl : 0.9 ≤ p := le_of_sq_le_sq (by unfold w at w5;linarith only [w5,range]) p0
  have wb : w^2 ≤ H*D := by
    linarith only [pow_le_pow_left₀ w0 w5 2,mul_le_mul_of_nonneg_right squared pos]
  have amp : x^2 ≤ 2*(8+H/4)*100/324*D := by
    let a := 2*((x+p/2)^2+y^2)-1/2
    have g : (a-2*p*x)^2 ≤ w^2/4 := by
      have u : 0 ≤ w/2+(a-2*p*x) := by unfold w a;linarith only [sq_nonneg x,sq_nonneg y]
      have v : 0 ≤ w/2-(a-2*p*x) := by
        unfold w a; linarith only [w1,sq_nonneg z,sq_nonneg x,sq_nonneg y]
      linarith only [mul_nonneg u v]
    change a^2 ≤ _ at top
    have t : (2*p*x)^2 ≤ 2*(8+H/4)*D := by
      linarith only [top,wb,g,sq_nonneg (2*a-2*p*x)]
    have r : 3.24*x^2 ≤ (2*p*x)^2 := by
      linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) pl 2) (sq_nonneg x)]
    linarith only [r,t]
  have m : d ≤ 5*R*D - 2.4*R*D + 0.28*H*D + 1.92*x^2 := by
    have b : 2*(1-p) ≤ w + 0.28*H*D := by
      have g : 1.9*(1-p) ≤ w := by
        unfold w
        linarith only [mul_nonneg (sub_nonneg.mpr pl) (sub_nonneg.mpr p1)]
      have r : 1.9^2*(1-p)^2 ≤ w^2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (mul_nonneg (by norm_num) (sub_nonneg.mpr p1)) g 2
      have t : (1-p)^2 ≤ 0.28*H*D := by linarith only [r,wb,sq_nonneg w]
      unfold w
      linarith only [t]
    unfold w at b
    linarith only [w1,w2,b,gain,sq_nonneg (4*y/3-10*z),sq_nonneg z]
  linarith only [m,amp,mul_le_mul_of_nonneg_right budget pos]
end Connect
#check Connect.phaseGain
#print axioms Connect.phaseGain
#check Connect.nearScalar
#print axioms Connect.nearScalar
