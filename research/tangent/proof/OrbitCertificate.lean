import OrbitMatrices

noncomputable section
namespace FrameBudget
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single Rest BasisF Finset LinearF Audit
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6500000
set_option maxRecDepth 4500

open scoped Matrix
theorem debit_unique (G H U D : Sq) (g : Gᵀ = G) (h : Hᵀ = H)
    (u : G*U = H) (d : G*D = H) :
    H*U = H*D := by
  have a : Dᵀ * G = H := by rw [←g,←Matrix.transpose_mul,d,h]
  calc
    H * U = Dᵀ * G * U := by rw [a]
    _ = Dᵀ * G * D := by rw [Matrix.mul_assoc,Matrix.mul_assoc,u,d]
    _ = H * D := by rw [a]

theorem exact_remainder (x : Input) (m : LeastFrame x) (D : Params →ₗ[ℝ] Params)
    (e : NormalSolution x D) (U : Sq) (u : gram (V x)*U = hessian90 x) :
    gram (liftMap x) - hessian90 x * U = gram (residual x D) := by
  have g : (gram (V x))ᵀ = gram (V x) := by
    ext i j : 2
    exact real_inner_comm (emb (V x (axis90 i))) (emb (V x (axis90 j)))
  have h : (hessian90 x)ᵀ = hessian90 x := by
    ext i j : 2
    exact LinearF.symmetric x (axis90 j) (axis90 i)
  rw [debit_unique _ _ _ _ g h u (normal_matrix x D e),schur_matrix x m D e]

theorem lower (x : Input) (k : ℝ) (s : Survivor x k) :
    (curvature x k).PosSemidef := by
  constructor
  · apply Matrix.IsHermitian.ext
    intro i j
    rw [star_trivial]
    exact k_symm x k (liftMap x (axis90 j)) (liftMap x (axis90 i))
  intro a
  rw [star_trivial,curvature_formula]
  exact (budget x k s (combine a) 0).1

theorem upper (x : Input) (k : ℝ) (s : Survivor x k) (D : Params →ₗ[ℝ] Params) :
    (cost x k • gram (residual x D) - curvature x k).PosSemidef := by
  constructor
  · apply Matrix.IsHermitian.ext
    intro i j
    simp only [star_trivial,Matrix.sub_apply,Matrix.smul_apply]
    have a := congrArg (fun M : Sq => M i j) (gram_pos (residual x D)).1.eq
    have b := congrArg (fun M : Sq => M i j) (lower x k s).1.eq
    simp only [Matrix.conjTranspose_apply,star_trivial] at a b
    rw [a,b]
  intro a
  rw [star_trivial,Matrix.sub_mulVec,Matrix.smul_mulVec,dotProduct_sub,dotProduct_smul,
    smul_eq_mul,gram_formula,curvature_formula,sub_nonneg]
  exact (budget x k s (combine a) (D (combine a))).2.2

def JointMatrix (x : Input) (k : ℝ) : Prop :=
  cross (liftMap x) (V x) = hessian90 x ∧
  (∀ c, Audit.radial x (liftMap x c) = 0 ∧ Audit.Lift x c (liftMap x c)) ∧
  (∀ c, vel x c = 0 → orbitH x c = 0) ∧
  (gram (V x)).PosSemidef ∧ (curvature x k).PosSemidef ∧
  (0 ≤ cost x k ∧ cost x k < 3*J k x+capJ k) ∧
  (∃ U : Sq, gram (V x) * U = hessian90 x) ∧
  ∀ U : Sq, gram (V x) * U = hessian90 x →
    let R := gram (liftMap x) - hessian90 x * U
    R.PosSemidef ∧ (cost x k • R - curvature x k).PosSemidef

theorem matrix_test (x : Input) (k : ℝ) (s : Survivor x k) (m : LeastFrame x) :
    JointMatrix x k := by
  obtain ⟨D,e⟩ := linear_solve x m
  have ku := s.1.2.2.2.2.2.1
  refine ⟨cross_eq x m,canonical x,kernel_incl x m,gram_pos _,lower x k s,cost_better x k ku,
    ⟨coords D,normal_matrix x D e⟩,?_⟩
  intro U u
  dsimp only
  rw [exact_remainder x m D e U u]
  exact ⟨gram_pos _,upper x k s D⟩

end FrameBudget
#check FrameBudget.debit_unique
#print axioms FrameBudget.debit_unique
#check FrameBudget.exact_remainder
#print axioms FrameBudget.exact_remainder
#check FrameBudget.lower
#print axioms FrameBudget.lower
#check FrameBudget.upper
#print axioms FrameBudget.upper
#check FrameBudget.matrix_test
#print axioms FrameBudget.matrix_test
