import TOrbit
import TDimension

noncomputable section
namespace FT
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single Rest BasisF Finset LinearF Audit FrameBudget
open scoped InnerProductSpace ComplexConjugate Matrix
set_option maxHeartbeats 6500000
set_option maxRecDepth 4600

open Module

def reduced (x : Input) := FullTest.slice x (velocities x)

def test (x : Input) (k : ℝ) := FullTest.mat x k (basisCol (reduced x))

theorem diagonal_phases (x : Input) (k : ℝ) (s : Slope x k) (i : Orb) :
    emb (generator (imTest i i) x) ∈ velocities x ∧
    ∀ w, Kform x k w (generator (imTest i i) x) = 0 := by
  have a : emb (generator (imTest i i) x) ∈ velocities x :=
    Submodule.subset_span ⟨_, imTest_skew i i,rfl⟩
  exact ⟨a,fun w => by simpa using kill x k s _ a w⟩

theorem dimension (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (q : 58 < 972*P₂ x) : finrank ℝ (reduced x) + finrank ℝ (velocities x) = 418 :=
  (slice_split x _ (orbit_tan x)).trans (tangent_dim x n p q)

theorem one_test (x : Input) (k : ℝ) (n : N x = 1) (p : P₁ x = 7/54) (s : Slope x k) :
    (test x k).PosSemidef ↔ PairProbe.LevelSign x k := by
  rw [test,← basis_test,reduced,← quotient_test x k s,← PairProbe.full_sign x k n p s]
  simp only [FullTest.passes,PairProbe.TangentSign,k_diag,neg_nonneg]

def valid (x : Input) (k : ℝ) : Prop :=
  N x = 1 ∧ P₁ x = 7/54 ∧ Slope x k ∧ finrank ℝ (tangent x) = 418 ∧
  finrank ℝ (reduced x) + finrank ℝ (velocities x) = 418 ∧
  (∀ w, Kform x k w x = 0) ∧ (∀ v ∈ velocities x, ∀ w, Kform x k w (emb.symm v) = 0) ∧
  (test x k).PosSemidef

theorem tensor_test (ψ : State) (alt : Alternating ψ) (n : normalized ψ)
    (p : p₁ ψ = 7/54)
    (mx : ∀ φ : State, Alternating φ → normalized φ → p₁ φ = 7/54 → p₂ φ ≤ p₂ ψ) :
    ∃ k : ℝ, |k| < 67/10 ∧ Slope (compress ψ) k ∧
    ∀ U : Matrix10, Unitary16.Unitary U →
      let x := Cut16.move U (compress ψ)
      P₂ x = p₂ ψ ∧ valid x k := by
  obtain ⟨nx,px,q⟩ := tensor_data ψ alt n p mx
  obtain ⟨k,s,b,_⟩ := tensor_recover ψ alt n p mx
  refine ⟨k,b,s,?_⟩
  intro U hu x
  have ny : N x = 1 := (Cut16.norm_preserved U hu _).trans nx
  have py : P₁ x = 7/54 := (Cut16.unchanged U hu _).1.trans px
  have ey : P₂ x = p₂ ψ := by
    unfold x
    rw [(Cut16.unchanged U hu _).2,P₂,tensor_compress ψ alt]
  have my : Ten.Maximal x := by
    intro z nz pz
    rw [ey]
    exact mx _ (tensor_alt _) ((tensor_norm _ (load_grade z)).trans ((load_norm _).trans nz)) pz
  have h : 58 < 972*P₂ x := by
    unfold x
    rw [(Cut16.unchanged U hu _).2]
    linarith
  have sk := multiplierMove U hu _ k s
  exact ⟨ey,ny,py,sk,tangent_dim x ny py h,dimension x ny py h,
    PairProbe.null_radial x k sk,kill x k sk,
    (one_test x k ny py sk).mpr (tangent_second x ny py my k sk)⟩

end FT
#check FT.diagonal_phases
#print axioms FT.diagonal_phases
#check FT.dimension
#print axioms FT.dimension
#check FT.one_test
#print axioms FT.one_test
#check FT.tensor_test
#print axioms FT.tensor_test
