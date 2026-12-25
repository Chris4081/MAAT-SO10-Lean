import OrbitHessian

noncomputable section
namespace LinearF
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single Rest BasisF Finset
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 4500000

open scoped Matrix Matrix.Norms.Operator
open NormedSpace

theorem velocity : HasFDerivAt (fun v => exp (𝔸:=Mat) ℝ (gen v))
    skewMap.toContinuousLinearMap 0 := by
  have h : HasFDerivAt (exp ℝ : Mat → Mat) (1 : Mat →L[ℝ] Mat)
      (skewMap.toContinuousLinearMap 0) := by
    rw [map_zero]
    exact hasFDerivAt_exp_zero
  exact h.comp 0 (skewMap.toContinuousLinearMap.hasFDerivAt)

abbrev Label := Plane × Bool

def axis90 (a : Label) : Params := fun i =>
  if i = a.1 then (if a.2 then Complex.I else 1) else 0
def component (v : Params) (a : Label) : ℝ := if a.2 then (v a.1).im else (v a.1).re
def hessian90 (x : Input) : Matrix Label Label ℝ := Matrix.of fun i j =>
  orbitH x (axis90 i) (axis90 j)
def form90 (x : Input) (c : Label → ℝ) :=
  ∑ i, ∑ j, c i * c j * hessian90 x i j

theorem labels90 : Fintype.card Label = 90 := by
  have n : Fintype.card Plane = 45 := by decide
  simp [Label,n]

theorem reconstruct (v : Params) :
    (∑ i, component v i • axis90 i) = v := by
  funext k
  rw [Fintype.sum_prod_type,sum_apply,sum_eq_single k]
  · simp [component,axis90,Complex.real_smul]
    rw [add_comm,Complex.re_add_im]
  · intro j _ ne
    simp [sum_apply,axis90, ne.symm]
  simp

theorem matrix_formula (x : Input) (c : Label → ℝ) :
    form90 x c = orbitH x (∑ i, c i • axis90 i) (∑ j, c j • axis90 j) := by
  simp only [form90,hessian90,Matrix.of_apply,map_sum,map_smul,
    ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  simp only [mul_sum,mul_assoc]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [LinearF.symmetric x (axis90 i) (axis90 j)]

theorem symmetric90 (x : Input) (i j : Label) : hessian90 x i j = hessian90 x j i :=
  LinearF.symmetric _ _ _

theorem matrix_iff (x : Input) :
    (∀ v, 0 ≤ orbitH x v v) ↔ (∀ c, 0 ≤ form90 x c) := by
  constructor
  · intro h c
    rw [matrix_formula]
    exact h _
  intro h v
  simpa only [matrix_formula,reconstruct] using h (component v)

theorem triple_test (x : Input) (m : LeastFrame x) (u v w : Params) (a b c : ℝ) :
    let H := orbitH x
    0 ≤ a^2 * H u u + b^2 * H v v + c^2 * H w w +
      2*(a*b*H u v + a*c*H u w + b*c*H v w) := by
  dsimp only
  have h := (required x m).2 (a • u + b • v + c • w)
  simp only [map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    smul_eq_mul,LinearF.symmetric x v u,LinearF.symmetric x w u,LinearF.symmetric x w v] at h
  linarith only [h]

end LinearF
#check LinearF.velocity
#print axioms LinearF.velocity
#check LinearF.labels90
#print axioms LinearF.labels90
#check LinearF.reconstruct
#print axioms LinearF.reconstruct
#check LinearF.matrix_formula
#print axioms LinearF.matrix_formula
#check LinearF.symmetric90
#print axioms LinearF.symmetric90
#check LinearF.matrix_iff
#print axioms LinearF.matrix_iff
#check LinearF.triple_test
#print axioms LinearF.triple_test
