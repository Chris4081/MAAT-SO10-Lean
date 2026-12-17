import MAATSO10.Exact
import MAATSO10.Witness
noncomputable section
namespace MAAT

theorem phi_data : N phi = 14 ∧ C phi = 168 ∧ tr4 phi = 588 ∧ P phi = 588 := by
  norm_num [P,phi,norm_castZ,cube_castZ,fourth_castZ,phiN,phiC,phiT]

theorem unit_data : N unitBlade = 1 ∧ C unitBlade = 0 ∧ P unitBlade = 0 := by
  norm_num [P,unitBlade,norm_castZ,cube_castZ,fourth_castZ,unitN,unitC,unitT]

theorem reference_data (v : ℝ) : N (X₀ v) = v^2 ∧ C (X₀ v) = 0 ∧ P (X₀ v) = 0 := by
  obtain ⟨hn,hc,hp⟩ := unit_data
  simp [X₀,N_scale,C_scale,P_scale,hn,hc,hp]

theorem reference_energy (v a b l : ℝ) : V v a b l (X₀ v) = 0 := by
  obtain ⟨hn,hc,hp⟩ := reference_data v
  simp [V,hn,hc,hp]

theorem cayley_value (v a b l : ℝ) :
    V v a b l (XC v b) = v^4*(3*a-12*|b|/Real.sqrt 14) :=
  cayley_energy phi_data.1 phi_data.2.1 phi_data.2.2.2 v a b l

theorem cayley_counterexample {v a b l : ℝ} (h : Conditions v a b l) :
    V v a b l (XC v b) < V v a b l (X₀ v) := by
  rw [reference_energy,cayley_value]
  exact lower_energy h

theorem cayley_nonzero {v b : ℝ} (hv : 0 < v) : C (XC v b) ≠ 0 := by
  unfold XC
  rw [C_scale,phi_data.2.1]
  split <;> exact mul_ne_zero (pow_ne_zero _ (div_ne_zero (by simp [hv.ne']) (by positivity))) (by norm_num)
end MAAT
