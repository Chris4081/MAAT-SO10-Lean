import Orbit89.Balance
import Orbit89.Metric

/- The defect in replacing the state by its flattened Yang model is small
   if both the spectral and purity deficits are small. -/
noncomputable section
namespace Orbit89
open Purity16 Fock16 DeletionFock16 FourCut
set_option maxHeartbeats 6200000

theorem scalar_error {a b d e t E W G B : ℝ} (a0 : 0 ≤ a)
    (b0 : 0 ≤ b) (d0 : 0 ≤ d) (t0 : 0 ≤ t) (ts : t ≤ 0.003)
    (masses : e = a-1/3 + (t+b-d)/2)
    (cost : b+d+1.5*(a-3*e)^2 + E ≤ 60*G) (ep : 0 ≤ E)
    (g : G ≤ 0.000048)
    (link : G = 31/27 + 8*t/9 + 5*t^2/24 - W)
    (budget : B = 27*(31/27-W)+(224/9)*t) :
    a ≤ 0.53 ∧
    31/27-W + t^2/30 + 2*t/9 + (8/3+64/45)*(a-1/2)^2 +
      4*a*(b-d)/3 + 4/3*a*t + E ≤ (25/11)*B := by
  let h := a-1/2
  let r := a-3*e
  have bal : 2*h = -r - 1.5*(t+b-d) := by unfold r h;linarith only [masses]
  have small : b+d ≤ 0.003 := by linarith only [cost,g,ep,sq_nonneg (a-3*e)]
  have odd : (b-d)^2 ≤ 0.003*(b+d) := by
    linarith only [mul_le_mul_of_nonneg_right small (add_nonneg b0 d0),mul_nonneg b0 d0]
  have td := mul_le_mul_of_nonneg_right ts t0
  have h2 : h^2 ≤ 0.32*r^2 + 0.03*(b+d) + 5*t^2 := by
    linarith only [congrArg (fun z : ℝ => z*h) bal,odd,
      sq_nonneg (r+25/16*h),sq_nonneg (t+3/20*h),sq_nonneg (b-d+3/40*h),sq_nonneg h]
  change b+d+1.5*r^2 + E ≤ 60*G at cost
  have aa : a ≤ 0.53 := by
    have hh : h^2 ≤ 0.03^2 := by
      linarith only [cost,ep,g,h2,small,b0,d0,td,ts]
    have h' := le_of_sq_le_sq hh (by norm_num)
    unfold h at h'
    linarith only [h']
  refine ⟨aa,?_⟩
  have pay : 4*a*(b-d)/3+4/3*a*t ≤ (2.2/3)*(b+d+t) := by
    linarith only [mul_le_mul_of_nonneg_right aa (add_nonneg b0 t0),mul_nonneg a0 d0,d0,b0,t0]
  have pay2 : (8/3+64/45)*h^2 + 4*a*(b-d)/3 + 4/3*a*t + E ≤
      60*G + 21*t^2 + (2.2/3)*t := by
    linarith only [cost,pay,h2,b0,d0,sq_nonneg r,sq_nonneg t]
  have gp : 0 ≤ G := by linarith only [cost,b0,d0,ep,sq_nonneg r]
  unfold h at pay2
  linarith only [pay2,link,budget,td,gp,t0,sq_nonneg t]

def budget (x : Paper16.Input) := 89 + 28*Dual89.distanceSq x - 972*Paper16.P₂ x

theorem frame_small (y : Space) (hy : grade 4 y) (n : ‖y‖^2 = 1)
    (tr : (∑ i, CPair.occ y i ^ 2) = 56/27) (hi : occupation y ≤ 8/3)
    (lo : 2.59 ≤ occupation y) {B : ℝ}
    (b : B = 27*(31/27-CPair.wt (CPair.coeff y))+(224/9)*(8/3-occupation y))
    (small : B ≤ 0.00125) :
    0.525 ≤ ‖shrink y‖^2 ∧ error y ≤ (25/11)*B := by
  have e : slack y = 31/27+8*(8/3-occupation y)/9+5*(8/3-occupation y)^2/24-
      CPair.wt (CPair.coeff y) := by unfold slack Dual89.cap; ring
  have gp : 0 ≤ slack y := sub_nonneg.mpr (by
    linarith only [Dual89.geometric y hy n (by linarith only [lo]) hi,sq_nonneg (Vout y)])
  have ts := mul_le_mul_of_nonneg_right (sub_le_sub_left lo (8/3)) (sub_nonneg.mpr hi)
  have gs : slack y ≤ 0.000048 := by linarith only [b,small,e,ts,hi]
  have t : 8/3-occupation y ≤ 0.003 := by linarith only [b,small,e,ts,gp]
  have f := frame_balance y hy n (by linarith only [t]) hi gs
  have total := total_mass first y
  have deg := (four y hy n).2.2.1
  have bal : mass first y 4 = mass first y 0-1/3+
      (8/3-occupation y+mass first y 1-mass first y 3)/2 := by linarith only [n,total,deg]
  obtain ⟨aa,pay⟩ := scalar_error (nonneg y 0) (nonneg y 1) (nonneg y 3) (sub_nonneg.mpr hi) t
    bal f (sq_nonneg (Vout y)) gs e b
  constructor
  · rw [shrink_norm,n];linarith only [aa]
  have h := price y hy n tr
  rw [excess,spread_exact y hy n tr] at h
  unfold error
  linarith only [pay,h,show 0 ≤ vectorError y from sq_nonneg _]

end Orbit89
#check Orbit89.scalar_error
#print axioms Orbit89.scalar_error
#check Orbit89.frame_small
#print axioms Orbit89.frame_small
