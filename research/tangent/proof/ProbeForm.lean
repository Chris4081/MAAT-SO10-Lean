import OrbitExplicit

noncomputable section
namespace PairProbe
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single Rest BasisF Finset LinearF Audit FrameBudget
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6500000
set_option maxRecDepth 4500

open scoped Matrix
def project (x : Input) : Input →ₗ[ℝ] Input :=
  emb.symm.toLinearMap.comp ((tangent x).starProjection.toLinearMap.comp emb.toLinearMap)

theorem project_tan (x v : Input) : emb (project x v) ∈ tangent x := by
  change emb (emb.symm ((tangent x).starProjection (emb v))) ∈ _
  rw [emb.apply_symm_apply,Submodule.starProjection_apply]
  exact Subtype.property _

theorem kept (x v : Input) (t : emb v ∈ tangent x) : project x v = v := by
  change emb.symm ((tangent x).starProjection (emb v)) = _
  rw [Submodule.starProjection_eq_self_iff.mpr t,emb.symm_apply_apply]

variable {ι : Type} [Fintype ι]
def compressK (x : Input) (k : ℝ) (Z : ι → Input) : Matrix ι ι ℝ :=
  Matrix.of fun i j => Kform x k (Z i) (Z j)

def InTest (Z : ι → Input) (w : Input) := w ∈ Submodule.span ℝ (Set.range Z)

theorem form_eval (x : Input) (k : ℝ) (Z : ι → Input) (a : ι → ℝ) :
    a ⬝ᵥ (compressK x k Z) *ᵥ a = -quadratic (lag x k) x (∑ i, a i • Z i) := by
  rw [←k_diag]
  simp only [Matrix.mulVec,dotProduct,compressK,Matrix.of_apply,map_sum,map_smul,
    ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem matrix_iff_test (x : Input) (k : ℝ) (Z : ι → Input) :
    (compressK x k Z).PosSemidef ↔
      ∀ w, InTest Z w → quadratic (lag x k) x w ≤ 0 := by
  constructor
  · intro h w hw
    obtain ⟨a,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hw
    have e := h.2 a
    rwa [star_trivial,form_eval,neg_nonneg] at e
  intro h
  constructor
  · apply Matrix.IsHermitian.ext
    intro i j
    rw [star_trivial]
    exact k_symm x k (Z j) (Z i)
  intro a
  rw [star_trivial,form_eval,neg_nonneg]
  exact h _ ((Submodule.mem_span_range_iff_exists_fun ℝ).mpr ⟨a,rfl⟩)

theorem span_tan (x : Input) (Z : ι → Input) (h : ∀ i, emb (Z i) ∈ tangent x)
    (w : Input) (hw : InTest Z w) : emb w ∈ tangent x := by
  obtain ⟨a,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hw
  rw [map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_smul]
  exact (tangent x).smul_mem _ (h i)

def TangentSign (x : Input) (k : ℝ) : Prop :=
  ∀ w, emb w ∈ tangent x → quadratic (lag x k) x w ≤ 0

def LevelSign (x : Input) (k : ℝ) : Prop :=
  ∀ w, normalResponse x w = 0 → quadratic (lag x k) x w ≤ 0

theorem necessary (x : Input) (k : ℝ) (s : Survivor x k) : LevelSign x k :=
  s.1.2.2.2.2.2.2.2.1

theorem on_tangent (x : Input) (k : ℝ) (s : LevelSign x k) : TangentSign x k :=
  fun w h => s w ((mem_tan x w).mp h).2

end PairProbe
#check PairProbe.project_tan
#print axioms PairProbe.project_tan
#check PairProbe.kept
#print axioms PairProbe.kept
#check PairProbe.form_eval
#print axioms PairProbe.form_eval
#check PairProbe.matrix_iff_test
#print axioms PairProbe.matrix_iff_test
#check PairProbe.span_tan
#print axioms PairProbe.span_tan
#check PairProbe.necessary
#print axioms PairProbe.necessary
#check PairProbe.on_tangent
#print axioms PairProbe.on_tangent
