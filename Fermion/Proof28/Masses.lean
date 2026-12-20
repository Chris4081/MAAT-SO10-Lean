import Proof28.Blocks
noncomputable section
namespace PairBox.Free
open Matrix Polynomial
open scoped Matrix
local notation "Y" => (Polynomial.X : Polynomial ℂ)

theorem mass_factor (z : CPair) (h : Feasible (mag z)) (v : cv z = 89/972) :
    (∏ i : E, (Y - C (18 * mass z i))) = (Y - 9)*(Y-1)^9 := by
  have b : 31/27 ≤ W (mag z) := by
    unfold cv at v
    linarith [dominate z]
  obtain ⟨i,hi⟩ := heavy _ h b
  have big : 18 * mass z i = 9 := by
    change 18 * ((mag z i ^ 2 : ℝ) : ℂ) = 9
    rw [hi]
    norm_num
  have small (j : E) (hj : j ∈ Finset.univ.erase i) :
      Y - C (18 * mass z j) = Y - 1 := by
    have e := others _ h b i hi j (Finset.mem_erase.mp hj).1
    have val : 18 * mass z j = 1 := by
      change 18 * ((mag z j ^ 2 : ℝ) : ℂ) = 1
      rw [e]
      norm_num
    rw [val,map_one]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),big,Finset.prod_congr rfl small,
      Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i)]
  norm_num [E,map_ofNat]

end PairBox.Free
