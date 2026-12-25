import Better.Wide
import Better.Joint
import Better.Tilt

noncomputable section
namespace Better
open Orbit89 Purity16 Fock16 DeletionFock16 FourCut
set_option maxHeartbeats 6500000

theorem error52 (y : Space) (hy : grade 4 y) (n : ‖y‖^2 = 1)
    (tr : ∑ i, CPair.occ y i ^ 2 = 56/27) (hi : occupation y ≤ 8/3)
    (lo : 2.653 ≤ occupation y) {B : ℝ}
    (b : B = 27*(31/27-CPair.wt (CPair.coeff y))+(224/9)*(8/3-occupation y))
    (small : B ≤ 0.010) : error y + 0.8*(mass first y 0-1/2)^2 ≤ 0.52*B := by
  obtain ⟨hl,_,deg,w,q,_,top⟩ := four y hy n
  obtain ⟨pay,ts,v,_,_,cost⟩ := wide_pre y hy n hi lo b small
  have t0 := sub_nonneg.mpr hi
  have g : slack y ≤ 0.000371 := by linarith only [pay,small,t0]
  have sp : 0 ≤ slack y := by
    unfold slack
    linarith only [Dual89.geometric y hy n (by linarith only [lo]) hi,sq_nonneg (Vout y)]
  have me : massError y ≤ 0.0154 := by linarith only [cost,small,t0]
  have delta : (6-occupation y)^2/12 - M y^2 ≤ slack y + Vout y^2/2 := by
    unfold slack Dual89.cap
    linarith only [q,w]
  have t : 8/3-occupation y ≤ 0.01235 := ts
  have range := pow_le_pow_left₀ (show 0 ≤ Vout y from Real.sqrt_nonneg _) v 2
  have charge := joint_curve82 y hy n v (by linarith only [me]) hi
  dsimp only at charge
  have total := total_mass first y
  rw [n] at total
  have bal : mass first y 4 = mass first y 0-1/3+
      (8/3-occupation y+mass first y 1-mass first y 3)/2 := by linarith only [total,deg]
  have eq : 10/3+(8/3-occupation y) = 6-occupation y := by ring
  have lc := lower_cost (nonneg y 1) (nonneg y 3) t0
    (show Vout y^2 ≤ 0.0064 by linarith only [range]) (show 0 ≤ M y from norm_nonneg _)
    total bal (by rw [eq]; exact top) (by rw [eq];linarith only [delta,g]) (by rw [eq];exact charge)
  rw [eq] at lc
  have odd : mass first y 1+mass first y 3 ≤ 0.0154 := by
    unfold massError at me
    linarith only [me,sq_nonneg (mass first y 0-3*mass first y 4)]
  have sign := signed_error (nonneg y 1) (nonneg y 3) t0 t odd bal
  have link : slack y = 31/27+8*(8/3-occupation y)/9+5*(8/3-occupation y)^2/24-
      CPair.wt (CPair.coeff y) := by unfold slack Dual89.cap; ring
  apply sharper_error t0 t sign (nonneg y 1) (nonneg y 3) lc delta sp link b
  have id := ledger y hy n tr
  rw [totalCost,incident_eq _ (shrink_grade hy),excess,spread_exact y hy n tr,topCost,required] at id
  unfold error
  linarith only [id,show 0 ≤ vectorError y from sq_nonneg _]

end Better
#check Better.error52
#print axioms Better.error52
