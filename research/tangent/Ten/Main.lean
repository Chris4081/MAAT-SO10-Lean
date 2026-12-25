import Ten.Equations
import Ten.Blade
import Ten.Pairs
noncomputable section
namespace Ten
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect
open scoped ComplexConjugate
set_option maxHeartbeats 6500000

def Across (x : Input) (k : ℝ) : Prop :=
  ∀ U : Matrix10, Unitary16.Unitary U → Diag (Cut16.move U x) → Eqns (Cut16.move U x) k

theorem natural_frame (x : Input) (n : N x = 1) (p : P₁ x = 7/54) :
    ∃ U : Matrix10, Unitary16.Unitary U ∧ Diag (Cut16.move U x) ∧
      Antitone (t (Cut16.move U x)) := by
  obtain ⟨U,hu,_,_,_,anti,_,sq,_,_,_⟩ := Attack91.frame x n
  rw [p] at sq
  exact ⟨U,hu,sq.trans (by norm_num),anti⟩

theorem score_positive (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (q : 58 < 972*P₂ x) : 0 < W x := by
  unfold W
  linarith only [q, Attack91.score x n p]

theorem common_unique (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (q : 58 < 972*P₂ x) (k : ℝ) (s : Slope x k)
    (U : Matrix10) (hu : Unitary16.Unitary U) (dg : Diag (Cut16.move U x)) :
    ∀ j : ℝ, Eqns (Cut16.move U x) j ↔ j = k := by
  have ny := (Cut16.norm_preserved U hu x).trans n
  obtain ⟨py,qy⟩ := Cut16.unchanged U hu x
  have pos := score_positive _ ny (py.trans p) (by rwa [qy])
  have e := all_frames x n p k s U hu dg
  intro j
  exact ⟨fun f => unique_axis _ ny dg pos j k f e,fun d => d.symm ▸ e⟩

theorem tensor_data (ψ : State) (alt : Alternating ψ) (n : normalized ψ)
    (p : p₁ ψ = 7/54)
    (mx : ∀ φ : State, Alternating φ → normalized φ → p₁ φ = 7/54 → p₂ φ ≤ p₂ ψ) :
    N (compress ψ) = 1 ∧ P₁ (compress ψ) = 7/54 ∧ 89 ≤ 972*P₂ (compress ψ) := by
  refine ⟨?_,?_,?_⟩
  · rw [N,← load_norm,← tensor_norm _ (load_grade _),tensor_compress ψ alt];exact n
  · rw [P₁,tensor_compress ψ alt,p]
  · have low := mx _ (tensor_alt _) ((tensor_norm _ (load_grade starState)).trans
      ((load_norm _).trans star_data.1.1)) star_data.1.2.1
    change P₂ starState ≤ p₂ ψ at low
    rw [P₂,tensor_compress ψ alt]
    linarith only [low,star_data.2]

/- Uniqueness here concerns the ten scalar tests themselves. -/
theorem tensor_ten (ψ : State) (alt : Alternating ψ) (n : normalized ψ)
    (p : p₁ ψ = 7/54)
    (mx : ∀ φ : State, Alternating φ → normalized φ → p₁ φ = 7/54 → p₂ φ ≤ p₂ ψ) :
    (∃ U : Matrix10, Unitary16.Unitary U ∧ Diag (Cut16.move U (compress ψ)) ∧
      Antitone (t (Cut16.move U (compress ψ)))) ∧
    ∃! k : ℝ, Across (compress ψ) k := by
  obtain ⟨nx,px,q⟩ := tensor_data ψ alt n p mx
  obtain ⟨k,⟨s,_⟩,_⟩ := tensor_cap ψ alt n p mx
  have fr := natural_frame _ nx px
  refine ⟨fr,k,all_frames _ nx px k s,?_⟩
  obtain ⟨U,hu,dg,_⟩ := fr
  intro j e
  exact (common_unique _ nx px (by linarith only [q]) k s U hu dg j).mp (e U hu dg)

theorem tensor_joint (ψ : State) (alt : Alternating ψ) (n : normalized ψ)
    (p : p₁ ψ = 7/54)
    (mx : ∀ φ : State, Alternating φ → normalized φ → p₁ φ = 7/54 → p₂ φ ≤ p₂ ψ) :
    ∃ k : ℝ, Slope (compress ψ) k ∧ k ≤ 13581/1664 ∧
      ∀ U : Matrix10, Unitary16.Unitary U →
        let x := Cut16.move U (compress ψ)
        Diag x → (∀ j : ℝ, Eqns x j ↔ j = k) ∧
        (∀ i, 2*(9-k)*h x i = 9*((2*t x i-1)*W x + ∑ j, missing x i j)) ∧
        (∀ j : Fin 210, bladeContraction x j = (bladeWeight x k j : ℂ)*conj (x j)) := by
  obtain ⟨nx,px,q⟩ := tensor_data ψ alt n p mx
  obtain ⟨k,⟨s,b⟩,_⟩ := tensor_cap ψ alt n p mx
  refine ⟨k,s,b,?_⟩
  intro U hu x dg
  have f := common_unique _ nx px (by linarith only [q]) k s U hu dg
  exact ⟨f,missing_equations x k ((f k).mpr rfl),bladeStationarity x
    ((Cut16.norm_preserved U hu _).trans nx) ((Cut16.unchanged U hu _).1.trans px) dg k
    (multiplierMove U hu _ k s)⟩

end Ten
#check Ten.natural_frame
#print axioms Ten.natural_frame
#check Ten.score_positive
#print axioms Ten.score_positive
#check Ten.common_unique
#print axioms Ten.common_unique
#check Ten.tensor_data
#print axioms Ten.tensor_data
#check Ten.tensor_ten
#print axioms Ten.tensor_ten
#check Ten.tensor_joint
#print axioms Ten.tensor_joint
