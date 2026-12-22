import Rows
import Family
noncomputable section
namespace SharedJ
open VPositive
set_option maxHeartbeats 4200000
variable {E J G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup J] [NormedAddCommGroup G]

-- Λ is the sum of the two largest squared singular values of J.
-- In a singular basis JE sees only the two omitted exterior indices.
theorem omitted (l : Fin 6 → ℝ) (e : Fin 6 → Fin 6 → ℝ) (L : ℝ)
    (pair : ∀ i j, i ≠ j → l i+l j ≤ L) (diag : ∀ i, e i i=0)
    (nn : ∀ i j, 0 ≤ e i j) :
    (∑ i, ∑ j, (l i+l j)*e i j) ≤ L*(∑ i, ∑ j, e i j) := by
  simp only [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  by_cases h : i=j
  · subst j; simp [diag]
  · exact mul_le_mul_of_nonneg_right (pair i j h) (nn i j)

theorem shared (W : J → E → G) (cap : ∀ a b, ‖W a b‖ ≤ ‖a‖*‖b‖)
    (j : Rows J) (F : Rows E) (unit : VPositive.mass j = 1) (un : VPositive.mass F = 1) :
    ∃ r : ℝ, 0 ≤ r ∧ r^2 ≤ left j*(1-left j) ∧ product W j F ≤ 1+r := by
  let r := 2*dotL j F*dotR j F
  have l : (dotL j F)^2 ≤ left j * left F := by
    unfold dotL left
    linarith only [sq_nonneg (‖j.a‖*‖F.b‖-‖j.b‖*‖F.a‖)]
  have w : (dotR j F)^2 ≤ right j * right F := by
    unfold dotR right
    linarith only [sq_nonneg (‖j.c‖*‖F.d‖-‖j.d‖*‖F.c‖)]
  have f1 : 0 ≤ left F := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have j1 : 0 ≤ left j := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have j2 : 0 ≤ right j := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hf : 4*left F*right F ≤ 1 := by
    unfold VPositive.mass at un
    linarith only [congrArg (fun x : ℝ => x^2) un,sq_nonneg (left F-right F)]
  refine ⟨r,?_,?_,?_⟩
  · unfold r dotL dotR
    positivity
  · have eq : 1-left j=right j := by unfold VPositive.mass at unit; linarith only [unit]
    rw [eq]
    unfold r
    linarith only [mul_le_mul l w (sq_nonneg _) (mul_nonneg j1 f1),
      mul_le_mul_of_nonneg_right hf (mul_nonneg j1 j2)]
  · unfold r
    linarith only [four W cap j F unit,un]

-- No constraint fixing g, X, Y, Z, or r. One p suffices.
theorem eliminate (L r X Y Z : ℝ)
    (mass : r^2 ≤ L*(1-L))
    (xa : X^2 ≤ 4*(0.21-0.198)*0.082) (ya : Y^2 ≤ 4*0.21*0.0055*L)
    (za : Family (Z^2/(4*0.25*0.14)) (1+r) (0.10555^2/(0.25*0.0875))) :
    X+Y+Z < 0.568 := by
  have t : 0.4*L+0.9165*r ≤ 0.7 := by
    linarith only [mass,sq_nonneg (L-0.7),sq_nonneg (r-0.45825)]
  have z := za 0.325 (by norm_num) (by norm_num)
  norm_num at z
  have lp : 0 ≤ L := by linarith only [mass,sq_nonneg L,sq_nonneg r]
  have lu : L ≤ 1 := by linarith only [mass,sq_nonneg (L-1),sq_nonneg r]
  linarith only [xa,ya,z,t,lp,lu,sq_nonneg (X-0.06274),sq_nonneg (Y-0.05687),
    sq_nonneg (Z-0.44746),sq_nonneg Y]

#print axioms omitted
#print axioms shared
#print axioms eliminate
end SharedJ
