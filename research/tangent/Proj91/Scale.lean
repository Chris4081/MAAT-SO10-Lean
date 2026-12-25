import Proj91.Geometry
import Affine.Scale

/-! Scale axes 0,1 by r and axes 2,3 by its reciprocal. The top output is
unchanged. The next output loses at most a factor r, including complex inputs. -/
noncomputable section
namespace Proj91
open Fock16 DeletionFock16 FourCut Finset
open Purity16 (Space Orb)
open CPair (occ dil dil_coeff)
set_option maxHeartbeats 5500000

def twist (x : Space) (r : ℝ) :=
  dil (dil (dil (dil x 0 r) 1 r) 2 r⁻¹) 3 r⁻¹

theorem twist_grade (x : Space) (hx : grade 4 x) (r : ℝ) :
    grade 4 (twist x r) := by
  apply CPair.dil_grade
  apply CPair.dil_grade
  apply CPair.dil_grade
  exact CPair.dil_grade _ hx _ _

theorem twist_proj (x : Space) (r : ℝ) (rp : 0 < r) (rl : r ≤ 1) :
    M (twist x r) = M x ∧ r * Vout x ≤ Vout (twist x r) := by
  have far (j : Fin 6) : last j ≠ 0 ∧ last j ≠ 1 ∧ last j ≠ 2 ∧ last j ≠ 3 := by
    fin_cases j <;> decide
  have frc : (r:ℂ) ≠ 0 := by exact_mod_cast rp.ne'
  have scaled (i j : Fin 6) :
      coeff (twist x r) (last i) (last j) = coeff x (last i) (last j) := by
    change CPair.coeff _ _ _ = CPair.coeff _ _ _
    simp [twist,dil_coeff,(far i).1,(far i).2.1,(far i).2.2.1,(far i).2.2.2,
      (far j).1,(far j).2.1,(far j).2.2.1,(far j).2.2.2]
    field_simp
  have semi (i : Fin 4) (j : Fin 6) :
      coeff (twist x r) (first i) (last j) =
        if i.val ≤ 1 then (↑r:ℂ)⁻¹ * coeff x (first i) (last j)
        else (↑r:ℂ) * coeff x (first i) (last j) := by
    have e0 : first 0 = 0 := rfl
    have e1 : first 1 = 1 := rfl
    have e2 : first 2 = 2 := rfl
    have e3 : first 3 = 3 := rfl
    change CPair.coeff _ _ _ = if i.val ≤ 1 then (↑r:ℂ)⁻¹ * CPair.coeff _ _ _
      else (↑r:ℂ) * CPair.coeff _ _ _
    fin_cases i <;> simp +decide [twist,dil_coeff,e0,e1,e2,e3,
      (far j).1,(far j).2.1,(far j).2.2.1,(far j).2.2.2] <;> field_simp <;> simp
  constructor
  · apply le_antisymm <;> apply le_of_sq_le_sq _ (norm_nonneg _)
    all_goals simp [M,TopMap16.top_norm,mn,scaled]
  · apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    change (r * Vout x)^2 ≤ Vout (twist x r)^2
    rw [mul_pow,v_sq,v_sq,vn,vn,mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [semi,←mul_pow]
    split <;> rw [norm_mul]
    · rw [norm_inv,Complex.norm_real,Real.norm_of_nonneg rp.le]
      have h : r ≤ r⁻¹ := by
        rw [← one_div,le_div_iff₀ rp]
        nlinarith
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right h (norm_nonneg _)) _
    · rw [Complex.norm_real,Real.norm_of_nonneg rp.le]

end Proj91
#print axioms Proj91.twist_grade
#print axioms Proj91.twist_proj
