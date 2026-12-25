import ProbeAxes
import ProbeRadial

noncomputable section
namespace PairProbe
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single Rest BasisF Finset LinearF Audit FrameBudget
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6500000
set_option maxRecDepth 4500

open scoped Matrix
variable {n : ℕ}

def combined (x : Input) (k : ℝ) (f : Fin n → Order10) :=
  compressK x k (testCol x f)

theorem principal (x : Input) (k : ℝ) (f : Fin n → Order10) (i j : Label) :
    combined x k f (.inl i) (.inl j) = curvature x k i j := rfl

theorem mixed (x : Input) (k : ℝ) (f : Fin n → Order10) (i : Label) (j : Pick n) :
    combined x k f (.inl i) (.inr j) =
      Kform x k (liftMap x (axis90 i)) (pairCol x f j) := rfl

theorem all_sign (x : Input) (k : ℝ) (f : Fin n → Order10) (s : LevelSign x k) :
    (combined x k f).PosSemidef := by
  apply (matrix_iff_test _ _ _).mpr
  exact fun w h => on_tangent x k s w (span_tan x _ (col_tan x f) w h)

theorem complete (x : Input) (k : ℝ) (f : Fin n → Order10) (hf : Covers f) :
    (combined x k f).PosSemidef ↔ TangentSign x k := by
  rw [combined,matrix_iff_test]
  simp_rw [covered_span x f hf]
  rfl

theorem exact22 (x : Input) (k : ℝ) (u : N x = 1) (p : P₁ x = 7/54) (s : Slope x k) :
    (combined x k perm22).PosSemidef ↔ LevelSign x k :=
  (complete x k perm22 covered22).trans (full_sign x k u p s)

def rawCol (f : Fin n → Order10) (j : Pick n) : Input :=
  bladeAxis (cell (f j.1) j.2.1) j.2.2

theorem detects (x w : Input) (k : ℝ) (f : Fin n → Order10)
    (raw : InTest (rawCol f) w) (t : emb w ∈ tangent x)
    (pos : 0 < quadratic (lag x k) x w) : ¬ (combined x k f).PosSemidef := by
  intro ps
  apply pos.not_ge
  apply (matrix_iff_test x k (testCol x f)).mp ps
  rw [← kept x w t]
  obtain ⟨a,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp raw
  unfold InTest
  rw [map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr i,rfl⟩)

theorem sandwich (x : Input) (k : ℝ) (u : N x = 1) (p : P₁ x = 7/54)
    (ku : k < 67/10) (s : Slope x k) (sign : LevelSign x k) :
    ∃ L : Input →ₗ[ℝ] Params, ∀ m (f : Fin m → Order10) (a : AllAxes m → ℝ),
      let w := ∑ i, a i • testCol x f i
      0 ≤ a ⬝ᵥ (combined x k f) *ᵥ a ∧
      a ⬝ᵥ (combined x k f) *ᵥ a ≤ cost x k * N (w - vel x (L w)) ∧
      ∀ d, N (w - vel x d) = N (w - vel x (L w)) + N (vel x (L w) - vel x d) := by
  obtain ⟨L,hL⟩ := solver x
  refine ⟨L,?_⟩
  intro m f a w
  have hw : InTest (testCol x f) w :=
    (Submodule.mem_span_range_iff_exists_fun ℝ).mpr ⟨a,rfl⟩
  have z := span_tan x _ (col_tan x f) w hw
  rw [combined,form_eval]
  exact ⟨neg_nonneg.mpr (on_tangent x k sign w z),
    upper_without_max x k u p ku s w ((mem_tan x w).mp z).1 _,pythagoras x w _ (hL w)⟩

end PairProbe
#check PairProbe.principal
#print axioms PairProbe.principal
#check PairProbe.mixed
#print axioms PairProbe.mixed
#check PairProbe.all_sign
#print axioms PairProbe.all_sign
#check PairProbe.complete
#print axioms PairProbe.complete
#check PairProbe.exact22
#print axioms PairProbe.exact22
#check PairProbe.detects
#print axioms PairProbe.detects
#check PairProbe.sandwich
#print axioms PairProbe.sandwich
