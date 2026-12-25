import MinFrame

noncomputable section
namespace BasisF
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 8500000

/-- The diagonal shift sets the third diagonal entry to zero. -/
def quad (A B C D E u v w : ℝ) :=
  A*u^2+2*B*u*v+C*v^2+2*(D*u+E*v)*w

def test (A B C D E : ℝ) :=
  D = 0 ∧ E = 0 ∧ 0 ≤ A ∧ 0 ≤ C ∧ B^2 ≤ A*C

theorem affine_zero (a d : ℝ) (h : ∀ t : ℝ, 0 ≤ a + 2*d*t) : d = 0 := by
  by_contra e
  have hh := h ((-1-a)/(2*d))
  rw [mul_div_cancel₀ _ (show 2*d ≠ 0 from mul_ne_zero (by norm_num) e)] at hh
  linarith only [hh]

theorem discriminant (A B C : ℝ) :
    (∀ u v : ℝ, 0 ≤ A*u^2+2*B*u*v+C*v^2) ↔
      0 ≤ A ∧ 0 ≤ C ∧ B^2 ≤ A*C := by
  constructor
  · intro h
    have a : 0 ≤ A := by simpa using h 1 0
    have c : 0 ≤ C := by simpa using h 0 1
    refine ⟨a,c,?_⟩
    rcases a.eq_or_lt with e|e
    · have b : B = 0 := affine_zero C B (fun t => by simpa [←e,add_comm] using h t 1)
      simp [b,←e]
    apply le_of_mul_le_mul_left _ e
    linarith only [h (-B) A]
  rintro ⟨a,c,b⟩ u v
  rcases a.eq_or_lt with e|e
  · have g : B = 0 := by nlinarith
    simpa [←e,g] using mul_nonneg c (sq_nonneg v)
  apply nonneg_of_mul_nonneg_right _ e
  linarith only [sq_nonneg (A*u+B*v),mul_nonneg (sub_nonneg.mpr b) (sq_nonneg v)]

theorem check_block (A B C D E : ℝ) :
    (∀ u v w : ℝ, u^2+v^2+w^2=1 → 0 ≤ quad A B C D E u v w) ↔ test A B C D E := by
  constructor
  · intro h
    have g (u v w : ℝ) : 0 ≤ quad A B C D E u v w := by
      by_cases e : u = 0 ∧ v = 0
      · simp [quad,e.1,e.2]
      have hp : 0 < u^2+v^2+w^2 := by
        push Not at e
        by_cases k : u = 0
        · exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (e k))) (sq_nonneg _)
        nlinarith [sq_pos_of_ne_zero k, sq_nonneg v,sq_nonneg w]
      let r := Real.sqrt (u^2+v^2+w^2)
      have hr : 0 < r := Real.sqrt_pos.mpr hp
      have hh := h (u/r) (v/r) (w/r) (by
        rw [div_pow,div_pow,div_pow,←add_div,←add_div,show r^2 = _ from Real.sq_sqrt hp.le,div_self hp.ne'])
      have l := mul_nonneg hh (sq_nonneg r)
      rw [show quad A B C D E (u/r) (v/r) (w/r)*r^2 = quad A B C D E u v w by
        unfold quad;field_simp] at l
      exact l
    exact ⟨affine_zero A D (fun t => by simpa [quad] using g 1 0 t),
      affine_zero C E (fun t => by simpa [quad] using g 0 1 t),
      (discriminant _ _ _).mp (fun u v => by simpa [quad] using g u v 0)⟩
  rintro ⟨rfl,rfl,z⟩ u v w _
  simpa [quad] using (discriminant _ _ _).mpr z u v

end BasisF
#check BasisF.affine_zero
#print axioms BasisF.affine_zero
#check BasisF.discriminant
#print axioms BasisF.discriminant
#check BasisF.check_block
#print axioms BasisF.check_block
