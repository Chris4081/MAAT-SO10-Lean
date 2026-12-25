import New90.Cost
/-! Exact rational separation of the two tail occupations at threshold 1.184.
All lines are certified on the six possible local occupation patterns. -/
noncomputable section
namespace New90
open Fock16 Purity16 CPair
set_option maxHeartbeats 6500000

theorem oblique90 (x : Space) (hx : grade 4 x) (h : ‖x‖^2 = 1)
    (w : 1.184 ≤ CPair.wt (CPair.coeff x)) (t : occ x 0 ≤ 0.743)
    (a : 0.16 ≤ occ x 8 + occ x 9) :
    1.15*occ x 0 - 0.61 < occ x 8 + occ x 9 := by
  by_contra! fail
  have E := energy x hx 0.6401 0.8432 0.4327 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have L := line x h 0.6401 0.8432 0.4327 0.61 0.743 0.16 (by norm_num) (by norm_num) t a fail
  obtain ⟨hu,hv⟩ := nonneg x 0.6401 0.8432 0.4327 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply (not_lt.mpr (w.trans E))
  have l0 : U x 0.6401 0.4327 + 0*Z x 0.8432 0.4327 ≤ 0.92265489 := by
    simpa only [one_mul] using L 1 0 1.562256 0 0.94036033 0.80187469 0.92265489 (by norm_num) (by norm_num) (by norm_num)
      (by intro i j hi hj; interval_cases i <;> interval_cases j <;> norm_num [uCost,zCost]) (by norm_num)
  have l1 : U x 0.6401 0.4327 + 0.308*Z x 0.8432 0.4327 ≤ 1.08410721 := by
    simpa only [one_mul] using L 1 0.308 1.72031055 0 0.76768532 0.84159638 1.08410721 (by norm_num) (by norm_num) (by norm_num)
      (by intro i j hi hj; interval_cases i <;> interval_cases j <;> norm_num [uCost,zCost]) (by norm_num)
  have l2 : U x 0.6401 0.4327 + 0.886*Z x 0.8432 0.4327 ≤ 1.44160888 := by
    simpa only [one_mul] using L 1 0.886 2.01691942 0 0.10291142 0.91613903 1.44160888 (by norm_num) (by norm_num) (by norm_num)
      (by intro i j hi hj; interval_cases i <;> interval_cases j <;> norm_num [uCost,zCost]) (by norm_num)
  have l3 : U x 0.6401 0.4327 + 0.948*Z x 0.8432 0.4327 ≤ 1.48506942 := by
    simpa only [one_mul] using L 1 0.948 2.0487356 0.00026364 0 0.92436421 1.48506942 (by norm_num) (by norm_num) (by norm_num)
      (by intro i j hi hj; interval_cases i <;> interval_cases j <;> norm_num [uCost,zCost]) (by norm_num)
  have vb : Z x 0.8432 0.4327 ≤ 0.8427448 := by
    simpa only [one_mul,zero_mul,zero_add] using L 0 1 0.51316424 1.92058722 0 1.79904236 0.8427448 (by norm_num) (by norm_num) (by norm_num)
      (by intro i j hi hj; interval_cases i <;> interval_cases j <;> norm_num [uCost,zCost]) (by norm_num)
  rcases le_or_gt (Z x 0.8432 0.4327) 0.524196 with h0|h0
  · exact segment 0.92265489 0 _ _ 0 0.524196 _ hu (by norm_num) hv h0 l0 (by norm_num) (by norm_num)
  rcases le_or_gt (Z x 0.8432 0.4327) 0.618515 with h1|h1
  · exact segment 1.08410721 0.308 _ _ 0.524196 0.618515 _ hu (by norm_num) h0.le h1 l1 (by norm_num) (by norm_num)
  rcases le_or_gt (Z x 0.8432 0.4327) 0.700976 with h2|h2
  · exact segment 1.44160888 0.886 _ _ 0.618515 0.700976 _ hu (by norm_num) h1.le h2 l2 (by norm_num) (by norm_num)
  exact segment 1.48506942 0.948 _ _ 0.700976 0.8427448 _ hu (by norm_num) h2.le vb l3 (by norm_num) (by norm_num)

end New90
#print axioms New90.oblique90
