import OrbitExplicit
/- Scalar certificates only. Rechecked against the project imports. -/
namespace CloudMatrix
theorem star_channel :
    (45056 - 1280^2 / 48 : ℝ) / (2 * 18^3) = 2048 / 2187 ∧
    (127401984 : ℝ) / (2 * 18^5) = 36 * (2048 / 2187) := by
  constructor <;> norm_num

theorem square_completion (g h l u : ℝ) (hg : 0 < g) :
    l - 2*u*h + u^2*g = (l-h^2/g) + g*(u-h/g)^2 := by
  field_simp
  ring

theorem saddle81 (z : ℝ) (pos : 0 ≤ z)
    (level : 23*z^2-174*z-9=0) :
    58+27*(36*(4*z+1))/(4*z+6)^2 = 81 ∧
    -576*(z-2)*(2*z+3) < 0 ∧
    0 < 294912*z*(z-1)^2*(2*z+3) ∧
    36 < 72*(z+2)/(2*z+3) := by
  have large : 2 < z := by
    by_contra! h
    linarith only [level,pos,mul_nonneg pos (sub_nonneg.mpr h)]
  have t : 0 < 2*z+3 := by linarith
  have u : 0 < z-1 := by linarith
  have v : 0 < z := by linarith
  refine ⟨?_,?_,?_,?_⟩
  · have hn : 0 < 4*z+6 := by positivity
    field_simp
    linarith only [level]
  · exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (sub_pos.mpr large)) t
  · positivity
  · rw [lt_div_iff₀ t]
    linarith
end CloudMatrix
#check CloudMatrix.star_channel
#print axioms CloudMatrix.star_channel
#check CloudMatrix.square_completion
#print axioms CloudMatrix.square_completion
#check CloudMatrix.saddle81
#print axioms CloudMatrix.saddle81
