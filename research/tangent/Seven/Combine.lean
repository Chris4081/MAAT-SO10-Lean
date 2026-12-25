import Seven.Consensus
import Seven.Phase
import Seven.GramExact
import Seven.Ledger
import Seven.SpecBound

noncomputable section
namespace Seven
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 8500000

/-- This predicate uses the full complex row, not just its length. -/
def Rows (x : Input) (k : ℝ) :=
  ∀ A ∈ triples, (row A).card = 7 ∧ loss x (mu k) A = 0 ∧
    Seven.weightedRow x k A = conj (DeletionFock16.phase Aᶜ) • dualRow x Aᶜ ∧
    (0 < inertia x A → fit x A = mu k) ∧
    ∀ v : V Orb, ‖v‖^2 * ‖⟪Seven.weightedRow x k A,v⟫_ℂ‖^2 ≤
      pairReserve x Aᶜ v * fourReserve x Aᶜ v

theorem rows_iff (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (k : ℝ) : Rows x k ↔ Slope x k := by
  constructor
  · intro rows
    exact (slope_iff x n p dg k).mpr fun A a => (rows A a).2.1
  intro s A a
  exact ⟨width A a,Seven.row_slope x n p dg k s A,weightedRow_eq x n p dg k s A,
    fun g => (row_agreement x n p dg k s A g).2,jointRows x n p dg k s A ((in_triples A).mp a)⟩

theorem consistency (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (k : ℝ) :
    Slope x k ↔ independentLoss x = 0 ∧ disagreement x (mu k) = 0 := by
  have g : 0 ≤ independentLoss x := Finset.sum_nonneg fun _ _ => loss_nonneg _ _ _
  have f : 0 ≤ disagreement x (mu k) :=
    Finset.sum_nonneg fun A _ => mul_nonneg (inertia_nonneg x A) (sq_nonneg _)
  rw [slope_iff x n p dg k,
    ←Finset.sum_eq_zero_iff_of_nonneg (s:=triples) (f:=loss x (mu k)) (fun A _ => loss_nonneg _ _ A),
    split]
  constructor
  · intro h;constructor <;> linarith only [g,f,h]
  · rintro ⟨h,i⟩;rw [h,i,add_zero]

/-- Every natural coordinate frame of a full maximizer. The conclusion
    uses one index k chosen before the frame and before all 120 triples. -/
theorem tensor_rows (ψ : State) (alt : Alternating ψ) (n : normalized ψ)
    (p : p₁ ψ = 7/54)
    (mx : ∀ φ : State, Alternating φ → normalized φ → p₁ φ = 7/54 → p₂ φ ≤ p₂ ψ) :
    triples.card = 120 ∧ 2.3716 < Attack91.L₄ (compress ψ) ∧
    ∃ k : ℝ, |k| < 67/10 ∧
      (∃ V : Matrix10, Unitary16.Unitary V ∧ Diag (Cut16.move V (compress ψ))) ∧
      ∀ U : Matrix10, Unitary16.Unitary U →
        let x := Cut16.move U (compress ψ)
        Diag x → orbitalK x = k ∧ (∀ r : ℝ, Rows x r ↔ r = k) ∧
          independentLoss x = 0 ∧ disagreement x (mu k) = 0 := by
  obtain ⟨nx,px,q⟩ := tensor_data ψ alt n p mx
  have low : 89 ≤ 972*P₂ (compress ψ) := by linarith only [q]
  obtain ⟨k,s,b,natural,all⟩ := tensor_recover ψ alt n p mx
  refine ⟨count,strongCut _ nx px low,k,b,natural,?_⟩
  intro U hu x d
  have ny : N x = 1 := (Cut16.norm_preserved U hu _).trans nx
  have py : P₁ x = 7/54 := (Cut16.unchanged U hu _).1.trans px
  have sy := multiplierMove U hu _ k s
  obtain ⟨_,read,uniq,_⟩ := all U hu d
  refine ⟨read,?_,(consistency x ny py d k).mp sy⟩
  intro r
  rw [rows_iff x ny py d r]
  exact ⟨fun sr => (uniq r).mp (of_slope x ny py d r sr),fun h => h.symm ▸ sy⟩

theorem tensor_residual (ψ : State) (alt : Alternating ψ) (n : normalized ψ)
    (p : p₁ ψ = 7/54) (U : Matrix10) (hu : Unitary16.Unitary U)
    (d : Diag (Cut16.move U (compress ψ))) :
    let x := Cut16.move U (compress ψ)
    ∀ k : ℝ, Slope (compress ψ) k ↔ Rows x k := by
  have nx : N (compress ψ) = 1 := by
    rw [N,← load_norm,← tensor_norm _ (load_grade _),tensor_compress ψ alt];exact n
  have px : P₁ (compress ψ) = 7/54 := by rw [P₁,tensor_compress ψ alt,p]
  intro x k
  rw [rows_iff x ((Cut16.norm_preserved U hu _).trans nx)
    ((Cut16.unchanged U hu _).1.trans px) d k]
  refine ⟨multiplierMove U hu _ k,?_⟩
  intro s
  obtain ⟨V,hv,left⟩ := undo U hu
  have e : Slope (Cut16.move V (Cut16.move U (compress ψ))) k := multiplierMove V hv x k s
  rwa [left] at e

end Seven
#check Seven.rows_iff
#print axioms Seven.rows_iff
#check Seven.consistency
#print axioms Seven.consistency
#check Seven.tensor_rows
#print axioms Seven.tensor_rows
#check Seven.tensor_residual
#print axioms Seven.tensor_residual
