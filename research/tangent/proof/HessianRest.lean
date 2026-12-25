import CoupledRest

noncomputable section
namespace Rest
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 8500000

/-- Real tangent vectors changing no individual occupation probability
    to first order. Includes all simultaneous changes on absent blades. -/
def silent (x v : Input) : Prop := ∀ j, (conj (x j)*v j).re = 0

def curvature (x : Input) (k : ℝ) (v : Input) :=
  9*wedgeQ x v + (9-k)*densityQ x v - 2*penalty x k*N v

theorem admissible (x v : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (h : silent x v) : normalResponse x v = 0 := by
  have add : normalResponse x (∑ j, bladeDir j (v j)) =
      ∑ j, normalResponse x (bladeDir j (v j)) := by
    simp only [normalResponse,directional_critical _ smooth_level,map_sum]
  rw [←expand v,add]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [(bladeNormal x n p dg j (v j)).2,h j,mul_zero,zero_mul]

theorem silent_norm (x v : Input) (h : silent x v) (r : ℝ) :
    N (line x v r) = N x + r^2*N v := by
  unfold N
  rw [Finset.mul_sum,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have ph := h j
  simp only [line,Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
    Complex.ofReal_re,Complex.ofReal_im] at ph ⊢
  linarith only [congrArg (fun t => 2*r*t) ph]

theorem exact_second (x v : Input) (n : N x = 1) (p : P₁ x = 7/54) (k : ℝ)
    (h : silent x v) : quadratic (lag x k) x v = curvature x k v := by
  rw [curvature,←wedge_exact,←density_exact]
  simp only [quadratic,lag_form x n p,silent_norm x v h,n]
  ring

theorem joint (x v : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (mx : Ten.Maximal x) (k : ℝ) (s : Slope x k)
    (h : silent x v) : curvature x k v ≤ 0 := by
  rw [←exact_second x v n p k h]
  exact tangent_second x n p mx k s v (admissible x v n p dg h)

theorem inactive (x v : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (mx : Ten.Maximal x) (k : ℝ) (s : Slope x k)
    (h : ∀ i, x i = 0 ∨ v i = 0) : curvature x k v ≤ 0 := by
  apply joint x v n p dg mx k s
  intro i
  rcases h i with a|a <;> simp [a]

theorem sector_phase (x : Input) (j : Fin 210) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (mx : Ten.Maximal x) (k : ℝ) (s : Slope x k)
    (g : ℕ → ℝ) : curvature x k (fun l => x l * Complex.I * (g (hits j l) : ℂ)) ≤ 0 := by
  apply joint x _ n p dg mx k s
  intro i
  simp only [← mul_assoc,Complex.conj_mul',Complex.mul_re,
    Complex.ofReal_im,mul_zero,sub_zero]
  simp [sq,Complex.mul_im]

end Rest
#check Rest.admissible
#print axioms Rest.admissible
#check Rest.silent_norm
#print axioms Rest.silent_norm
#check Rest.exact_second
#print axioms Rest.exact_second
#check Rest.joint
#print axioms Rest.joint
#check Rest.inactive
#print axioms Rest.inactive
#check Rest.sector_phase
#print axioms Rest.sector_phase
