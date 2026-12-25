import Ten.Spectrum
noncomputable section
namespace Ten
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect
open scoped ComplexConjugate
set_option maxHeartbeats 6500000

def orbitalK (x : Input) := 9*(1-optimal x)

theorem read_k (x : Input) (n : N x = 1) (dg : Diag x)
    (pos : 0 < W x) (k : ℝ) (e : Eqns x k) : orbitalK x = k := by
  rw [orbitalK,fitted_eqns x n dg pos k e,mu];ring

/-- Single scalar, determined by the field in every natural frame. -/
theorem tensor_recover (ψ : State) (alt : Alternating ψ) (n : normalized ψ)
    (p : p₁ ψ = 7/54)
    (mx : ∀ φ : State, Alternating φ → normalized φ → p₁ φ = 7/54 → p₂ φ ≤ p₂ ψ) :
    ∃ k : ℝ, Slope (compress ψ) k ∧ |k| < 67/10 ∧
      (∃ V : Matrix10, Unitary16.Unitary V ∧ Diag (Cut16.move V (compress ψ))) ∧
      ∀ U : Matrix10, Unitary16.Unitary U →
        let x := Cut16.move U (compress ψ)
        Diag x → 0 < Var x ∧ orbitalK x = k ∧
          (∀ j : ℝ, Eqns x j ↔ j = k) ∧ residualSq x 1 = (k/9)^2*Var x ∧
          (∀ i, (9-k)*h x i = 9*t x i*W x - 9/2*w x i) ∧
          (∀ j : Fin 210, bladeContraction x j = (bladeWeight x k j : ℂ)*conj (x j)) := by
  obtain ⟨nx,px,q⟩ := tensor_data ψ alt n p mx
  obtain ⟨k,b,s,_,r⟩ := tensor_window ψ alt n p mx
  obtain ⟨V,hv,dv,_⟩ := natural_frame _ nx px
  refine ⟨k,s,b,⟨V,hv,dv⟩,?_⟩
  intro U hu x dg
  have ny : N x = 1 := (Cut16.norm_preserved U hu _).trans nx
  have py : P₁ x = 7/54 := (Cut16.unchanged U hu _).1.trans px
  have sy : Slope x k := multiplierMove U hu _ k s
  have e := (r U hu dg).1
  have f : Eqns x k := (e k).mpr rfl
  have w := score_positive x ny py (by
    unfold x
    rw [(Cut16.unchanged U hu _).2]
    linarith only [q])
  exact ⟨variance_regular x ny dg w,read_k x ny dg w k f,e,
    matched_loss x ny py dg k sy,f,bladeStationarity x ny py dg k sy⟩

theorem tensor_small (ψ : State) (alt : Alternating ψ) (n : normalized ψ)
    (p : p₁ ψ = 7/54) (low : Attack91.L₄ (compress ψ) ≤ 179/78) :
    972*p₂ ψ ≤ 89 := by
  have nx : N (compress ψ) = 1 := by
    rw [N,← load_norm,← tensor_norm _ (load_grade _),tensor_compress ψ alt];exact n
  have px : P₁ (compress ψ) = 7/54 := by rw [P₁,tensor_compress ψ alt,p]
  have z := small_top _ nx px low
  rwa [P₂,tensor_compress ψ alt] at z

/-- No existential price or arbitrary scalar replacement. -/
def Region (x : Input) : Prop :=
  Tests x (orbitalK x) ∧ 179/78 < Attack91.L₄ x ∧ remaining89 x ∧
  (∀ j : Fin 210, 0 < bladeWeight x (orbitalK x) j → 0 < ‖x j‖^2 →
    0 < allowance x (orbitalK x) j) ∧
  (∀ A : Finset Orb, A.card = 3 →
    (∑ B, if A ⊆ B then (W x - (1-orbitalK x/9)*(occSum x B-56/27))^2 *
      ‖load x B‖^2 else 0) ≤ pairMass x Aᶜ *
    (∑ B, if Disjoint B A then ‖load x B‖^2 else 0))

theorem final_iff :
    IsGreatest {q : ℝ | ∃ ψ : State, Alternating ψ ∧ normalized ψ ∧
        p₁ ψ = 7/54 ∧ p₂ ψ = q} (89/972) ↔
      ∀ x : Input, Region x → 0 ≤ scalarDeficit x := by
  rw [tensor_reduction]
  constructor
  · intro test x h
    exact test x _ h.1
  intro test x k t'
  have preserved := t'
  obtain ⟨n,p,dg,_,s,_,e,_⟩ := t'
  apply (scalar_equiv x n p dg k s).mpr
  by_contra! q
  have pos := score_positive x n p (by linarith only [q])
  have f := read_k x n dg pos k ((e k).mpr rfl)
  have region : Region x := by
    unfold Region
    rw [f]
    refine ⟨preserved,lt_of_not_ge (fun l => q.not_ge (small_top x n p l)),
      (global_result.2.2 x n p).2.2 q,?_,tripleBound x n p dg k s⟩
    exact fun j b a => lt_of_not_ge (fun bad => q.not_ge (one_blade x n p dg k s j b a bad))
  exact q.not_ge (projected_bound x n p dg (test x region))

end Ten
#check Ten.read_k
#print axioms Ten.read_k
#check Ten.tensor_recover
#print axioms Ten.tensor_recover
#check Ten.tensor_small
#print axioms Ten.tensor_small
#check Ten.final_iff
#print axioms Ten.final_iff
