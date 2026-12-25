import New90.Cost
/-! Exact rational separation of the two tail occupations at threshold 1.211.
All lines are certified on the six possible local occupation patterns. -/
noncomputable section
namespace New90
open Fock16 Purity16 CPair
set_option maxHeartbeats 6500000

theorem second (x : Space) (hx : grade 4 x) (h : ‖x‖^2 = 1)
    (w : 1.211 ≤ CPair.wt (CPair.coeff x)) (t : occ x 0 ≤ 0.735)
    (a : 0.187 ≤ occ x 8 + occ x 9) :
    1.15*occ x 0 - 0.586 < occ x 8 + occ x 9 := by
  by_contra! fail
  have E := energy x hx 0.63726 0.83186 0.459605 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have L := line x h 0.63726 0.83186 0.459605 0.586 0.735 0.187 (by norm_num) (by norm_num) t a fail
  obtain ⟨hu,hv⟩ := nonneg x 0.63726 0.83186 0.459605 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply (not_lt.mpr (w.trans E))
  have l0 : U x 0.63726 0.459605 + 0*Z x 0.83186 0.459605 ≤ 0.9153954 := by
    simpa only [one_mul] using L 1 0 1.56921832 0 0.95684239 0.81039845 0.9153954 (by norm_num) (by norm_num) (by norm_num)
      (by intro i j hi hj; interval_cases i <;> interval_cases j <;> norm_num [uCost,zCost]) (by norm_num)
  have l1 : U x 0.63726 0.459605 + 0.3384*Z x 0.83186 0.459605 ≤ 1.10526054 := by
    simpa only [one_mul] using L 1 0.3384 1.75618527 0 0.78442115 0.86047453 1.10526054 (by norm_num) (by norm_num) (by norm_num)
      (by intro i j hi hj; interval_cases i <;> interval_cases j <;> norm_num [uCost,zCost]) (by norm_num)
  have l2 : U x 0.63726 0.459605 + 0.8976*Z x 0.83186 0.459605 ≤ 1.47221282 := by
    simpa only [one_mul] using L 1 0.8976 2.06514485 0 0.21498742 0.94322437 1.47221282 (by norm_num) (by norm_num) (by norm_num)
      (by intro i j hi hj; interval_cases i <;> interval_cases j <;> norm_num [uCost,zCost]) (by norm_num)
  have l3 : U x 0.63726 0.459605 + 1.03744*Z x 0.83186 0.459605 ≤ 1.57755028 := by
    simpa only [one_mul] using L 1 1.03744 2.14240685 0 0.00000466 0.96391775 1.57755028 (by norm_num) (by norm_num) (by norm_num)
      (by intro i j hi hj; interval_cases i <;> interval_cases j <;> norm_num [uCost,zCost]) (by norm_num)
  have vb : Z x 0.83186 0.459605 ≤ 0.86436895 := by
    simpa only [one_mul,zero_mul,zero_add] using L 0 1 0.55250292 1.76805726 0 1.68542006 0.86436895 (by norm_num) (by norm_num) (by norm_num)
      (by intro i j hi hj; interval_cases i <;> interval_cases j <;> norm_num [uCost,zCost]) (by norm_num)
  rcases le_or_gt (Z x 0.83186 0.459605) 0.561067 with h0|h0
  · exact segment 0.9153954 0 _ _ 0 0.561067 _ hu (by norm_num) hv h0 l0 (by norm_num) (by norm_num)
  rcases le_or_gt (Z x 0.83186 0.459605) 0.656209 with h1|h1
  · exact segment 1.10526054 0.3384 _ _ 0.561067 0.656209 _ hu (by norm_num) h0.le h1 l1 (by norm_num) (by norm_num)
  rcases le_or_gt (Z x 0.83186 0.459605) 0.753271 with h2|h2
  · exact segment 1.47221282 0.8976 _ _ 0.656209 0.753271 _ hu (by norm_num) h1.le h2 l2 (by norm_num) (by norm_num)
  exact segment 1.57755028 1.03744 _ _ 0.753271 0.86436895 _ hu (by norm_num) h2.le vb l3 (by norm_num) (by norm_num)

end New90
#print axioms New90.second
