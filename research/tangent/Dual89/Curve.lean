import Dual89.Tangent

/-! Quadratic support with a zero intercept loss at t=0. -/
noncomputable section
namespace Dual89
open BFProj FourCut Purity16 Fock16
set_option maxHeartbeats 4800000

theorem curve {r m v L t : ℝ} (rp : 0 < r) (rr : r^2 = 12)
    (data : Data m v L) (tp : 0 ≤ t) (small : t^2 ≤ 0.028) :
    r*m + t*v ≤ 6-L + (1.36-0.42*L)*t^2 := by
  obtain ⟨a,b,c,d,U,R,h,q,g,P,Q,X,Y,Z,ha,hb,hc,hd,hu,hr,hh,hb',total,degree,
    common,p,qh,x,y,z,mm,vv⟩ := data
  have sp := sq_nonneg t
  have ap : 0 ≤ 2-0.32*t^2 := by linarith only [small]
  have bp : 0 ≤ 3-0.07*t^2 := by linarith only [small]
  have ss := mul_le_mul_of_nonneg_left small sp
  have pp : r*P ≤ (2-0.32*t^2)*a+(6+1.02*t^2)*U := by
    apply block ha hu ap (by positivity)
    rw [mul_pow,rr]
    have k : 12 ≤ (2-0.32*t^2)*(6+1.02*t^2) := by linarith only [ss,sp]
    linarith only [p,mul_le_mul_of_nonneg_right k (mul_nonneg ha hu)]
  have qq : r*Q ≤ (3-0.07*t^2)*h+(4+0.1*t^2)*d := by
    apply block hh hd bp (by positivity)
    rw [mul_pow,rr]
    have k : 12 ≤ (3-0.07*t^2)*(4+0.1*t^2) := by linarith only [ss,sp]
    linarith only [qh,mul_le_mul_of_nonneg_right k (mul_nonneg hh hd)]
  have xx : t*X ≤ (3-0.07*t^2)*(b-h)+(0.34*t^2)*U := by
    apply block (sub_nonneg.mpr hb') hu bp (by positivity)
    have k : t^2 ≤ (3-0.07*t^2)*(0.34*t^2) := by linarith only [ss,sp]
    linarith only [mul_le_mul_of_nonneg_left x sp,
      mul_le_mul_of_nonneg_right k (mul_nonneg (sub_nonneg.mpr hb') hu)]
  have yy : t*Y ≤ 6*R+(t^2/6)*b := by
    apply block hr hb (by norm_num) (by positivity)
    linarith only [mul_le_mul_of_nonneg_left y sp]
  have zz : t*Z ≤ 1*d+(t^2*g^2)*c := by
    apply block hd hc (by norm_num) (by positivity)
    linarith only [mul_le_mul_of_nonneg_left z sp]
  have cg := mul_le_mul_of_nonneg_right (joint rp rr common sp small) hc
  linarith only [pp,qq,xx,yy,zz,cg,mul_le_mul_of_nonneg_left mm rp.le,
    mul_le_mul_of_nonneg_left vv tp,total,degree,congrArg (fun w : ℝ => w*t^2) total,
    congrArg (fun w : ℝ => w*t^2) degree,mul_nonneg sp hb,mul_nonneg sp hd,mul_nonneg sp hr]

theorem near {m v L : ℝ} (d : Data m v L) (m0 : 0 ≤ m)
    (v0 : 0 ≤ v) (vb : v ≤ 0.085) (lo : 2.584 ≤ L) (hi : L ≤ 8/3) :
    m^2+0.503*v^2 ≤ (6-L)^2/12 := by
  have rr := Real.sq_sqrt (show (0:ℝ) ≤ 12 by norm_num)
  have vs := pow_le_pow_left₀ v0 vb 2
  have w := curve (Real.sqrt_pos.mpr (by norm_num)) rr d (show 0 ≤ 1.8*v by positivity)
    (by linarith only [vs])
  have k : Real.sqrt 12*m ≤ 6-L-0.909*v^2 := by
    linarith only [w,mul_le_mul_of_nonneg_right lo (sq_nonneg v),sq_nonneg v]
  have f := pow_le_pow_left₀ (by positivity) k 2
  rw [mul_pow,rr] at f
  linarith only [f,mul_le_mul_of_nonneg_right hi (sq_nonneg v),
    mul_le_mul_of_nonneg_left vs (sq_nonneg v),sq_nonneg v]

end Dual89
#print axioms Dual89.curve
#print axioms Dual89.near
