import OrbitSchur
import OrbitQuadratic
import Mathlib.LinearAlgebra.Matrix.PosDef

noncomputable section
namespace FrameBudget
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single Rest BasisF Finset LinearF Audit
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6500000
set_option maxRecDepth 4500

open scoped Matrix
abbrev Sq := Matrix Label Label ℝ
abbrev TestMap := Params →ₗ[ℝ] Input

def combine (a : Label → ℝ) : Params := ∑ i, a i • axis90 i
def coords (D : Params →ₗ[ℝ] Params) : Sq := Matrix.of fun i j => component (D (axis90 j)) i
def cross (A B : TestMap) : Sq := Matrix.of fun i j => ⟪emb (A (axis90 i)),emb (B (axis90 j))⟫_ℝ
def gram (A : TestMap) := cross A A
def residual (x : Input) (D : Params →ₗ[ℝ] Params) : TestMap := liftMap x - (V x).comp D
def curvature (x : Input) (k : ℝ) : Sq := Matrix.of fun i j =>
  Kform x k (liftMap x (axis90 i)) (liftMap x (axis90 j))

theorem cross_formula (A B : TestMap) (a b : Label → ℝ) :
    a ⬝ᵥ (cross A B) *ᵥ b = ⟪emb (A (combine a)),emb (B (combine b))⟫_ℝ := by
  simp only [Matrix.mulVec,dotProduct,cross,Matrix.of_apply,combine,map_sum,map_smul,
    sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem gram_formula (A : TestMap) (a : Label → ℝ) :
    a ⬝ᵥ (gram A) *ᵥ a = N (A (combine a)) := by
  rw [gram,cross_formula,real_inner_self_eq_norm_sq,norm_emb]

theorem gram_pos (A : TestMap) : (gram A).PosSemidef := by
  constructor
  · apply Matrix.IsHermitian.ext
    intro i j
    rw [star_trivial]
    exact real_inner_comm (emb (A (axis90 i))) (emb (A (axis90 j)))
  intro a
  rw [star_trivial,gram_formula]
  exact sum_nonneg fun _ _ => sq_nonneg _

theorem curvature_formula (x : Input) (k : ℝ) (a : Label → ℝ) :
    a ⬝ᵥ (curvature x k) *ᵥ a = -quadratic (lag x k) x (liftMap x (combine a)) := by
  rw [←k_diag]
  simp only [Matrix.mulVec,dotProduct,curvature,Matrix.of_apply,combine,map_sum,map_smul,
    ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem cross_coords (A B : TestMap) (D : Params →ₗ[ℝ] Params) :
    cross A B * coords D = cross A (B.comp D) := by
  ext i j : 2
  rw [Matrix.mul_apply]
  simp only [cross,coords,Matrix.of_apply,LinearMap.comp_apply]
  have e := congrArg (fun c => ⟪emb (A (axis90 i)),emb (B c)⟫_ℝ) (reconstruct (D (axis90 j)))
  simp only [map_sum,map_smul,inner_sum,real_inner_smul_right] at e
  rw [←e]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem cross_eq (x : Input) (m : LeastFrame x) :
    cross (liftMap x) (V x) = hessian90 x := by
  ext i j : 2
  exact (inner_emb _ _).trans (link x m (axis90 i) (axis90 j))

theorem normal_matrix (x : Input) (D : Params →ₗ[ℝ] Params) (e : NormalSolution x D) :
    gram (V x) * coords D = hessian90 x := by
  rw [gram,cross_coords]
  ext i j : 2
  rw [cross,Matrix.of_apply,real_inner_comm,inner_emb]
  exact (e (axis90 j) (axis90 i)).trans (LinearF.symmetric x _ _)

theorem schur_matrix (x : Input) (m : LeastFrame x) (D : Params →ₗ[ℝ] Params) (e : NormalSolution x D) :
    gram (liftMap x) - hessian90 x * coords D = gram (residual x D) := by
  rw [←cross_eq x m,cross_coords]
  ext i j : 2
  let c := axis90 i
  let d := axis90 j
  have t := is_best x m D e d (D c)
  change ⟪emb (liftMap x c),emb (liftMap x d)⟫_ℝ - ⟪emb (liftMap x c),emb (vel x (D d))⟫_ℝ =
    ⟪emb (liftMap x c - vel x (D c)),emb (liftMap x d - vel x (D d))⟫_ℝ
  rw [map_sub,map_sub,inner_sub_left,inner_sub_right,inner_sub_right,
    real_inner_comm (liftMap x d |> emb) (emb (vel x (D c))),
    real_inner_comm (emb (vel x (D d))) (emb (vel x (D c)))]
  rw [inner_emb (vel x (D d)),inner_emb (liftMap x d),t,sub_self,sub_zero]

end FrameBudget
#check FrameBudget.cross_formula
#print axioms FrameBudget.cross_formula
#check FrameBudget.gram_formula
#print axioms FrameBudget.gram_formula
#check FrameBudget.gram_pos
#print axioms FrameBudget.gram_pos
#check FrameBudget.curvature_formula
#print axioms FrameBudget.curvature_formula
#check FrameBudget.cross_coords
#print axioms FrameBudget.cross_coords
#check FrameBudget.cross_eq
#print axioms FrameBudget.cross_eq
#check FrameBudget.normal_matrix
#print axioms FrameBudget.normal_matrix
#check FrameBudget.schur_matrix
#print axioms FrameBudget.schur_matrix
