import Seven.Pivot

noncomputable section
namespace Seven
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 8500000

/-- Four triples through one blade share ONE residual. Overlapping test
    columns must be added before taking the squared norm. -/
def through (j : Fin 210) := triples.filter (fun A => j ∈ row A)
abbrev Mix := Finset Orb → Fin 210 → ℂ

def combined (x : Input) (j : Fin 210) (c : Mix) (z : ℂ) :=
  (∑ A ∈ through j, testColumn x j A (c A) 0) - z • bladeForm x j

def credit (x : Input) (k : ℝ) (j : Fin 210) (c : Mix) (z : ℂ) :=
  2*(∑ A ∈ through j, output x k j A (c A)).re - ‖combined x j c z‖^2

theorem credit_exact (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (k : ℝ) (s : Slope x k) (j : Fin 210) (c : Mix) (z : ℂ) :
    credit x k j c z + ‖bladeResidual x k j - combined x j c z‖^2 =
      2*disjointMass x j*bladeSlack x k j := by
  have e : ⟪bladeResidual x k j,combined x j c z⟫_ℂ =
      ∑ A ∈ through j, output x k j A (c A) := by
    rw [combined,inner_sub_right,inner_sum,inner_smul_right,ortho x n p dg k s,
      mul_zero,sub_zero]
    exact Finset.sum_congr rfl fun A _ => measured x n p dg k s j A (c A) 0
  rw [credit,norm_sub_sq (𝕜:=ℂ),e,bladeDefect x n p dg k s]
  rw [show ∀ v : ℂ, RCLike.re v = v.re from fun _ => rfl]
  ring

def budgetLeft (x : Input) (k : ℝ) (j : Fin 210) (c : Mix) (z : ℂ) :=
  2*disjointMass x j *
    (allowance x k j - (bladeWeight x k j * ‖x j‖^2 * rowReserve x j +
      5/3*disjointMass x j*spill x j)) - 5/3*credit x k j c z

theorem ledger (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (k : ℝ) (s : Slope x k) (j : Fin 210) (c : Mix) (z : ℂ) :
    budgetLeft x k j c z =
      2*disjointMass x j * (bladeWeight x k j * ‖x j‖^2) * ((972*P₂ x-89)/27)
      + 5/3*‖bladeResidual x k j - combined x j c z‖^2 := by
  have u := coordinate_identity x n p k (of_slope x n p dg k s) j
  unfold remainder at u
  unfold budgetLeft
  linear_combination -2 * disjointMass x j * u - 5/3 * credit_exact x n p dg k s j c z

theorem positive_mass (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (k : ℝ) (s : Slope x k) (j : Fin 210)
    (b : 0 < bladeWeight x k j) (a : 0 < ‖x j‖^2) : 0 < disjointMass x j := by
  have e : 0 ≤ disjointMass x j := by rw [←mask_disjoint]; exact sq_nonneg _
  rcases e.eq_or_lt with h|h
  · have u := bladeBound x n p dg k s j
    rw [←h,mul_zero] at u
    exact False.elim ((not_le.mpr (mul_pos (pow_pos b 2) a)) u)
  exact h

theorem one_pivot (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (k : ℝ) (s : Slope x k) (j : Fin 210)
    (b : 0 < bladeWeight x k j) (a : 0 < ‖x j‖^2) (c : Mix) (z : ℂ)
    (test : budgetLeft x k j c z ≤ 0) : 972*P₂ x ≤ 89 := by
  by_contra! h
  have e := positive_mass x n p dg k s j b a
  have pos := mul_pos (mul_pos (mul_pos (show (0:ℝ)<2 by norm_num) e) (mul_pos b a))
    (show 0 < (972*P₂ x-89)/27 by linarith only [h])
  linarith only [pos,test,ledger x n p dg k s j c z,sq_nonneg ‖bladeResidual x k j - combined x j c z‖]

theorem zero_credit (x : Input) (k : ℝ) (j : Fin 210) :
    credit x k j 0 0 = 0 := by
  simp [credit,combined,output,testColumn,demand,pooled,
    show cut j 0 = 0 by ext i : 1; simp [cut]]

theorem dominates (x : Input) (n : N x = 1) (dg : Diag x) (k : ℝ) (j : Fin 210)
    (b : 0 ≤ bladeWeight x k j) :
    budgetLeft x k j 0 0 ≤ 2*disjointMass x j*allowance x k j := by
  have e : 0 ≤ disjointMass x j := by rw [←mask_disjoint]; exact sq_nonneg _
  obtain ⟨h,i⟩ := reserves x n dg j
  rw [budgetLeft,zero_credit,mul_zero,sub_zero]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)

end Seven
#check Seven.credit_exact
#print axioms Seven.credit_exact
#check Seven.ledger
#print axioms Seven.ledger
#check Seven.positive_mass
#print axioms Seven.positive_mass
#check Seven.one_pivot
#print axioms Seven.one_pivot
#check Seven.zero_credit
#print axioms Seven.zero_credit
#check Seven.dominates
#print axioms Seven.dominates
