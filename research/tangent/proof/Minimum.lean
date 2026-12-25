import Seven.Final
noncomputable section
namespace SevenAudit
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 4800000

theorem cut_add (j : Fin 210) (u v : PairSpace) :
    cut j (u + v) = cut j u + cut j v := by
  ext i : 1
  by_cases h : i ∈ allowedPairs j <;> simp [Seven.cut,h]

theorem cut_mul (j : Fin 210) (a : ℂ) (u : PairSpace) :
    cut j (a • u) = a • cut j u := by
  ext i : 1
  by_cases h : i ∈ allowedPairs j <;> simp [Seven.cut,h]

def join (x : Input) (j : Fin 210) : (Mix × ℂ) →ₗ[ℂ] PairSpace where
  toFun := fun u => combined x j u.1 u.2
  map_add' := by
    intro u v
    simp only [combined, testColumn, pooled, Prod.fst_add, Prod.snd_add, Pi.add_apply,
      add_smul, Finset.sum_add_distrib, cut_add, zero_smul,sub_zero]
    abel
  map_smul' := by
    intro a u
    change combined x j (a • u.1) (a • u.2) = a • combined x j u.1 u.2
    simp only [combined, testColumn, pooled, Pi.smul_apply, smul_assoc, ← Finset.smul_sum, cut_mul, zero_smul,sub_zero,smul_sub]

def plane (x : Input) (j : Fin 210) := LinearMap.range (join x j)
def best (x : Input) (k : ℝ) (j : Fin 210) : PairSpace :=
  (plane x j).starProjection (bladeResidual x k j)
def floorCost (x : Input) (k : ℝ) (j : Fin 210) : ℝ :=
  2*disjointMass x j*(allowance x k j -
    (bladeWeight x k j*‖x j‖^2 * rowReserve x j + 5/3*disjointMass x j*spill x j))
    - 5/3*‖best x k j‖^2

theorem attained (x : Input) (k : ℝ) (j : Fin 210) :
    ∃ c : Mix, ∃ z : ℂ, combined x j c z = best x k j := by
  have h : best x k j ∈ plane x j := ((plane x j).orthogonalProjection (bladeResidual x k j)).property
  obtain ⟨⟨c,z⟩,hz⟩ := h
  exact ⟨c,z,hz⟩

theorem dot (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (k : ℝ) (s : Slope x k) (j : Fin 210) (c : Mix) (z : ℂ) :
    ⟪best x k j,combined x j c z⟫_ℂ = ∑ A ∈ through j, output x k j A (c A) := by
  have d : combined x j c z ∈ plane x j := ⟨(c,z),rfl⟩
  have h : bladeResidual x k j - best x k j ∈ (plane x j)ᗮ :=
    Submodule.sub_starProjection_mem_orthogonal _
  have g := (Submodule.mem_orthogonal' _ _).mp h _ d
  rw [inner_sub_left,sub_eq_zero] at g
  rw [←g,combined,inner_sub_right,inner_sum,inner_smul_right,ortho x n p dg k s,
      mul_zero,sub_zero]
  exact Finset.sum_congr rfl fun A _ => measured x n p dg k s j A (c A) 0

theorem budget_split (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (k : ℝ) (s : Slope x k) (j : Fin 210) (c : Mix) (z : ℂ) :
    budgetLeft x k j c z = floorCost x k j + 5/3*‖best x k j - combined x j c z‖^2 := by
  rw [budgetLeft,floorCost,credit,norm_sub_sq (𝕜:=ℂ),dot x n p dg k s]
  rw [show ∀ v : ℂ, RCLike.re v = v.re from fun _ => rfl]
  ring

theorem minimum (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (k : ℝ) (s : Slope x k) (j : Fin 210) :
    IsLeast {v : ℝ | ∃ c : Mix, ∃ z : ℂ, budgetLeft x k j c z = v} (floorCost x k j) := by
  obtain ⟨c,z,e⟩ := attained x k j
  constructor
  · exact ⟨c,z,by rw [budget_split x n p dg k s,e,sub_self,norm_zero];ring⟩
  · rintro _ ⟨u,v,rfl⟩
    rw [budget_split x n p dg k s]
    exact le_add_of_nonneg_right (by positivity)

theorem minimum_distance (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (k : ℝ) (s : Slope x k) (j : Fin 210) :
    floorCost x k j = 2*disjointMass x j * (bladeWeight x k j * ‖x j‖^2) *
    ((972*P₂ x-89)/27) + 5/3*‖bladeResidual x k j - best x k j‖^2 := by
  obtain ⟨c,z,e⟩ := attained x k j
  have a := ledger x n p dg k s j c z
  rw [budget_split x n p dg k s,e,sub_self,norm_zero] at a
  linarith only [a]

end SevenAudit
#check SevenAudit.cut_add
#print axioms SevenAudit.cut_add
#check SevenAudit.cut_mul
#print axioms SevenAudit.cut_mul
#check SevenAudit.attained
#print axioms SevenAudit.attained
#check SevenAudit.dot
#print axioms SevenAudit.dot
#check SevenAudit.budget_split
#print axioms SevenAudit.budget_split
#check SevenAudit.minimum
#print axioms SevenAudit.minimum
#check SevenAudit.minimum_distance
#print axioms SevenAudit.minimum_distance
