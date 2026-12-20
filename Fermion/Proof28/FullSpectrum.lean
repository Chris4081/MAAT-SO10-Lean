import Proof28.Masses
import Proof28.PairSpectrum
noncomputable section
namespace PairBox.Free
open Matrix Polynomial
open scoped Matrix
local notation "Y" => (Polynomial.X : Polynomial ℂ)

private lemma collect_factors (a b c d : Polynomial ℂ) :
    a*(b*(c*(c*d))) * (b*c^9)^4 = a * b^5 * c^38 * d := by ring

def gamma2 (z : CPair) := (1/6:ℂ) • gammaRaw z

theorem spectrum108 (z : CPair) (h : Feasible (mag z)) (v : cv z = 89/972) :
    ((108:ℂ) • gamma2 z).charpoly =
      (Y-25) * (Y-9)^5 * (Y-1)^38 * Y := by
  rw [gamma2,smul_smul,show (108:ℂ)*(1/6)=18 by norm_num,
      scaled_factor,pair_spectrum z h v,mass_factor z h v]
  have e : (∏ i : V, (Y - C (eig5 i))) =
      (Y-25)*((Y-9)*((Y-1)*((Y-1)*Y))) := by
    simp [V,Fin.prod_univ_succ,eig5,map_ofNat]
  rw [e,collect_factors]

theorem ten_quartets (z : CPair) (U : Matrix Two Two ℂ) (h : Uᴴ * U = 1) :
    10 ≤ quartets (U * gamma2 z * Uᴴ) := necessary z (1/6) U h

end PairBox.Free
