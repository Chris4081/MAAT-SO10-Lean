import ColumnsRest
import MiddleRest

noncomputable section
namespace Rest
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 8500000

/-- The subspace depends on the one- and zero-hit sectors. The argument
    of the projection is the exterior square of the two-hit sector. -/
def defect (x : Input) (j : Fin 210) :=
  square x j - (plane x j).starProjection (square x j)

theorem covered (x : Input) (j : Fin 210) :
    maskedForm x (allowedPairs j) - square x j ∈ plane x j := by
  rw [sectors]
  have h : (∑ l, if 3 ≤ hits j l then x l • cut j (bladeForm x l) else 0)
      ∈ plane x j := by
    refine Submodule.sum_mem _ (fun l _ => ?_)
    split
    · exact (plane x j).smul_mem _ (nearby x j l ‹_›)
    exact (plane x j).zero_mem
  exact (plane x j).add_mem h h

theorem single_extra (x : Input) (k : ℝ) (j : Fin 210) :
    ∃ c : Mix, ∃ z : ℂ, bladeResidual x k j =
    combined x j c z + (disjointMass x j : ℂ) • square x j := by
  have h : bladeResidual x k j - (disjointMass x j : ℂ) • square x j ∈ plane x j := by
    rw [bladeResidual,sub_right_comm,← smul_sub]
    exact (plane x j).sub_mem ((plane x j).smul_mem _ (covered x j))
      ((plane x j).smul_mem _ (primary x j))
  obtain ⟨⟨c,z⟩,e⟩ := h
  exact ⟨c,z,sub_eq_iff_eq_add.mp e.symm⟩

theorem remainder (x : Input) (k : ℝ) (j : Fin 210) :
    bladeResidual x k j - best x k j = (disjointMass x j : ℂ) • defect x j := by
  obtain ⟨c,z,h⟩ := single_extra x k j
  have mem : combined x j c z ∈ plane x j := ⟨(c,z),rfl⟩
  rw [best,h,map_add,map_smul,Submodule.starProjection_eq_self_iff.mpr mem,
    defect,smul_sub]
  abel

theorem membership (x : Input) (k : ℝ) (j : Fin 210) :
    bladeResidual x k j ∈ plane x j ↔
      disjointMass x j = 0 ∨ square x j ∈ plane x j := by
  rw [←Submodule.starProjection_eq_self_iff,eq_comm,←sub_eq_zero,
    show (plane x j).starProjection (bladeResidual x k j) = best x k j from rfl,
    remainder,smul_eq_zero,defect,sub_eq_zero,eq_comm (a:=square x j),
    Submodule.starProjection_eq_self_iff,Complex.ofReal_eq_zero]

theorem budget (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (k : ℝ) (s : Slope x k) (j : Fin 210) :
    floorCost x k j = 2*disjointMass x j * (bladeWeight x k j * ‖x j‖^2) *
      ((972*P₂ x-89)/27) + 5/3*(disjointMass x j)^2*‖defect x j‖^2 := by
  rw [minimum_distance x n p dg k s j,remainder,norm_smul,mul_pow,Complex.norm_real,
    Real.norm_eq_abs,sq_abs]
  ring

theorem active (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (k : ℝ) (s : Slope x k) (j : Fin 210)
    (b : 0 < bladeWeight x k j) (a : 0 < ‖x j‖^2) :
    bladeResidual x k j ∈ plane x j ↔ square x j ∈ plane x j := by
  rw [membership,or_iff_right (positive_mass x n p dg k s j b a).ne']

end Rest
#check Rest.covered
#print axioms Rest.covered
#check Rest.single_extra
#print axioms Rest.single_extra
#check Rest.remainder
#print axioms Rest.remainder
#check Rest.membership
#print axioms Rest.membership
#check Rest.budget
#print axioms Rest.budget
#check Rest.active
#print axioms Rest.active
