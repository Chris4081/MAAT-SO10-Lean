import Connect.NearCurve
import Connect.NearTilt

noncomputable section
namespace Connect
open Orbit89 Purity16 Fock16 DeletionFock16 FourCut Better
set_option maxHeartbeats 6500000

theorem nearFrame (y : Space) (hy : grade 4 y) (n : ‖y‖^2 = 1)
    (tr : ∑ i, CPair.occ y i ^ 2 = 56/27) (hi : occupation y ≤ 8/3)
    {D : ℝ} (dist : D = (8/9)*(8/3-occupation y))
    (challenge : 31/27 ≤ CPair.wt (CPair.coeff y))
    (small : D ≤ 1/100000) :
    error y + 0.8*(mass first y 0-1/2)^2 ≤ 9.82*D ∧ 0.546 ≤ ‖shrink y‖^2 := by
  let B := 27*(31/27-CPair.wt (CPair.coeff y))+(224/9)*(8/3-occupation y)
  have b : B = 27*(31/27-CPair.wt (CPair.coeff y))+(224/9)*(8/3-occupation y) := rfl
  have tight : B ≤ 0.00028 := by linarith only [b,dist,small,challenge]
  have lo : 2.653 ≤ occupation y := by linarith only [dist,small]
  obtain ⟨hl,_,deg,w,q,_,top⟩ := four y hy n
  obtain ⟨pay,_,_,chargeV,_,cost⟩ := wide_pre y hy n hi lo b (by linarith only [tight])
  have t0 := sub_nonneg.mpr hi
  have t : 8/3-occupation y ≤ 0.000012 := by linarith only [small,dist]
  have g : slack y ≤ 0.000011 := by linarith only [pay,tight,t0]
  have me : massError y + (8/3-occupation y) ≤ 0.00044 := by linarith only [cost,tight]
  have delta : (6-occupation y)^2/12 - M y^2 ≤ slack y + Vout y^2/2 := by
    unfold slack Dual89.cap
    linarith only [q,w]
  have range : Vout y ^ 2 ≤ 0.000144 := by linarith only [chargeV,pay,tight,t,t0]
  have v : Vout y ≤ 0.012 := le_of_sq_le_sq (by linarith only [range]) (by norm_num)
  have charge := nearCurve y hy n v (by linarith only [me,t0]) hi
  dsimp only at charge
  have total := total_mass first y
  rw [n] at total
  have bal : mass first y 4 = mass first y 0-1/3+
      (8/3-occupation y+mass first y 1-mass first y 3)/2 := by linarith only [total,deg]
  have eq : 10/3+(8/3-occupation y) = 6-occupation y := by ring
  have lc := nearPrice (nonneg y 1) (nonneg y 3) t0 range (show 0 ≤ M y from norm_nonneg _)
    total bal (by rw [eq]; exact top) (by rw [eq];linarith only [delta,g]) (by rw [eq];exact charge)
  rw [eq] at lc
  have odd : 8/3-occupation y+mass first y 1+mass first y 3 ≤ 0.00044 := by
    unfold massError at me
    linarith only [me,sq_nonneg (mass first y 0-3*mass first y 4)]
  have sign := nearSigned (nonneg y 1) (nonneg y 3) t0 odd bal
  have link : slack y = 31/27+8*(8/3-occupation y)/9+5*(8/3-occupation y)^2/24-
      CPair.wt (CPair.coeff y) := by unfold slack Dual89.cap; ring
  constructor
  · apply nearPay t0 t sign (nonneg y 1) (nonneg y 3) lc delta link dist challenge
    have id := ledger y hy n tr
    rw [totalCost,incident_eq _ (shrink_grade hy),excess,spread_exact y hy n tr,topCost,required] at id
    unfold error
    linarith only [id,show 0 ≤ vectorError y from sq_nonneg _]
  · have limit := wide_charge y hy n hi lo b (by linarith only [tight])
    have m : (mass first y 0-1/2)^2 ≤ 0.01^2 := by
      linarith only [limit,nonneg y 1,nonneg y 3,t0,tight]
    rw [shrink_norm,n]
    linarith only [le_of_sq_le_sq m (by norm_num : (0:ℝ) ≤ 0.01)]
end Connect
#check Connect.nearFrame
#print axioms Connect.nearFrame
