import ProbeForm
import PairCells
import CoverTable

noncomputable section
namespace PairProbe
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single Rest BasisF Finset LinearF Audit FrameBudget
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6500000
set_option maxRecDepth 4500

theorem covered22 : Covers perm22 := by
  rintro ⟨s,h⟩
  refine ⟨(Fin.ofNat 22 (lookup s / 10),Fin.ofNat 10 (lookup s % 10)),?_⟩
  exact Subtype.ext (table_ok s h)

theorem minimum_cover : IsLeast {n : ℕ | ∃ f : Fin n → Order10, Covers f} 22 := by
  refine ⟨⟨perm22,covered22⟩,?_⟩
  rintro n ⟨f,h⟩
  exact need22 f h

def bladeAxis (a : Purity16.Blade) (b : Bool) : Input :=
  Pi.single (numbering.symm a) (if b then Complex.I else 1)

theorem restore (v : Input) :
    (∑ i : Ix, ((v i).re • bladeAxis (numbering i) false +
                 (v i).im • bladeAxis (numbering i) true)) = v := by
  funext j
  rw [sum_apply,sum_eq_single j]
  · simp [bladeAxis,Complex.real_smul]
  · intro i _ ne
    simp [bladeAxis,ne.symm]
  simp

abbrev Pick (n : ℕ) := Fin n × Fin 10 × Bool
abbrev AllAxes (n : ℕ) := Label ⊕ Pick n
variable {n : ℕ}
def pairCol (x : Input) (f : Fin n → Order10) (a : Pick n) : Input :=
  project x (bladeAxis (cell (f a.1) a.2.1) a.2.2)

def testCol (x : Input) (f : Fin n → Order10) : AllAxes n → Input :=
  Sum.elim (fun a => liftMap x (axis90 a)) (pairCol x f)

theorem axes_count (n : ℕ) : Fintype.card (AllAxes n) = 90 + 20*n := by
  rw [Fintype.card_sum,labels90]
  simp [Pick]
  ring

theorem col_tan (x : Input) (f : Fin n → Order10) (i : AllAxes n) :
    emb (testCol x f i) ∈ tangent x := by
  cases i with
  | inl a => exact lift_tan x (axis90 a)
  | inr a => exact project_tan x _

theorem span_all {ι : Type} (x : Input) (Z : ι → Input) (v : Input) (hv : emb v ∈ tangent x)
    (h : ∀ i b, InTest Z (project x (bladeAxis (numbering i) b))) : InTest Z v := by
  have g : InTest Z (project x v) := by
    unfold InTest
    rw [←restore v,map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [map_add,map_smul,map_smul]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (h i false)) (Submodule.smul_mem _ _ (h i true))
  rw [kept x v hv] at g
  exact g

theorem covered_span (x : Input) (f : Fin n → Order10) (h : Covers f) (w : Input) :
    InTest (testCol x f) w ↔ emb w ∈ tangent x := by
  refine ⟨span_tan x _ (col_tan x f) w,fun t => span_all x _ w t ?_⟩
  intro i b
  obtain ⟨⟨a,j⟩,eq⟩ := h (numbering i)
  apply Submodule.subset_span
  exact ⟨Sum.inr (a,j,b),by rw [←eq];rfl⟩

end PairProbe
#check PairProbe.covered22
#print axioms PairProbe.covered22
#check PairProbe.minimum_cover
#print axioms PairProbe.minimum_cover
#check PairProbe.restore
#print axioms PairProbe.restore
#check PairProbe.axes_count
#print axioms PairProbe.axes_count
#check PairProbe.col_tan
#print axioms PairProbe.col_tan
#check PairProbe.span_all
#print axioms PairProbe.span_all
#check PairProbe.covered_span
#print axioms PairProbe.covered_span
