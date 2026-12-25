import Ten.Eliminate
import Ten.WeightedGap
import Ten.BladePool
import Ten.SecondSharp
import Ten.PhaseReference
noncomputable section
namespace Ten
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect
open scoped ComplexConjugate
set_option maxHeartbeats 6500000

/-- All tests refer to the SAME complex input and the SAME real number.
No premise here assumes maximality, pairing, a nearest chart or a Hessian certificate. -/
def Tests (x : Input) (k : ℝ) : Prop :=
  N x = 1 ∧ P₁ x = 7/54 ∧ Diag x ∧ Antitone (t x) ∧
  Slope x k ∧ |k| < 67/10 ∧ (∀ j : ℝ, Eqns x j ↔ j=k) ∧
  (∀ i, 7/180 < t x i ∧ t x i < 137/180) ∧
  (∀ u, normalResponse x u = 0 → quadratic (lag x k) x u ≤ 0) ∧
  (∀ i j a b, a*h x i + b*h x j = 0 → pairCurvature x k i j a b ≤ 0) ∧
  (∀ j, bladeContraction x j = (bladeWeight x k j:ℂ)*conj (x j)) ∧
  (∀ j, 2*disjointMass x j + (1-k/9)*exchangeMass x j ≤ bladeWeight x k j) ∧
  (∀ j, (bladeWeight x k j)^2*‖x j‖^2 ≤ outsideMass x j * disjointMass x j) ∧
  (∀ I c, 4*‖demand x k I c‖^2 ≤ ‖maskedForm x (bladePool I)‖^2 * ‖pooled x I c‖^2) ∧
  (∀ b : Orb → ℝ, (∀ i, 0 < b i ∧ b i ≤ 1) →
    4*(K x)^2 ≤ charge x b*((∑ i, b i - 2)*K x + rowPenalty x b)) ∧
  18/13*edgeCost x ≤ G x ∧ 248/729+(k/9)^2*Var x + 18/13*edgeCost x < Var x ∧
  Var x ≤ 761/1000 ∧ (∀ j, ¬ Protected x j)

theorem filtered (x : Input) (n : N x = 1) (p : P₁ x = 7/54) (mx : Maximal x)
    (dg : Diag x) (anti : Antitone (t x)) (q : 89 < 972*P₂ x)
    (k : ℝ) (s : Slope x k) : Tests x k := by
  have b : 31/27 ≤ W x := by unfold W; linarith only [q, Attack91.score x n p]
  have pos := score_positive x n p (by linarith only [q])
  obtain ⟨bound,g,v⟩ := window x n p dg k s q
  have e := of_slope x n p dg k s
  refine ⟨n,p,dg,anti,s,bound,?_,uniform_floor x n b,tangent_second x n p mx k s,
    pair_test x n p mx dg k s,bladeStationarity x n p dg k s,
    exchange_test x n p mx dg k s,bladeBound x n p dg k s,poolBound x n p dg k s,
    weightedDisc x p dg,edge_loss x n p dg q.le,g,v,?_⟩
  · intro j
    exact ⟨fun f => unique_axis x n dg pos j k f e,fun d => d.symm ▸ e⟩
  · intro j h
    exact q.not_ge (protected_cap x n p dg k s j h)

def Pending : Prop := ∀ x : Input, ∀ k : ℝ, Tests x k → 0 ≤ scalarDeficit x

theorem reduction : Optimum ↔ Pending := by
  constructor
  · rintro mx x k ⟨n,p,dg,_,s,_⟩
    have le : P₂ x ≤ 89/972 := mx.2 ⟨x,n,p,rfl⟩
    exact (scalar_equiv x n p dg k s).mpr (by linarith only [le])
  intro test
  obtain ⟨_,⟨⟨x,n,p,rfl⟩,mx⟩,lo,_⟩ := global_result.1
  obtain ⟨U,hu,dg,anti⟩ := natural_frame x n p
  let y := Cut16.move U x
  have ny : N y = 1 := (Cut16.norm_preserved U hu _).trans n
  have py : P₁ y = 7/54 := (Cut16.unchanged U hu _).1.trans p
  have eq : P₂ y = P₂ x := (Cut16.unchanged U hu x).2
  have my : Maximal y := by
    intro z nz pz
    rw [eq]
    exact mx ⟨z,nz,pz,rfl⟩
  have q : 972*P₂ y ≤ 89 := by
    by_contra! h
    have c := critical y ny py my
    obtain ⟨k,⟨s,_⟩,_⟩ := regular_price y ny py (by linarith only [h]) c
    have f := test y k (filtered y ny py my dg anti h k s)
    exact h.not_ge ((scalar_equiv y ny py dg k s).mp f)
  refine ⟨⟨x,n,p,by linarith only [lo,q,eq]⟩,?_⟩
  exact fun a h => (mx h).trans (by linarith only [q,eq])

theorem tensor_reduction :
    IsGreatest {q : ℝ | ∃ ψ : State, Alternating ψ ∧ normalized ψ ∧
        p₁ ψ = 7/54 ∧ p₂ ψ = q} (89/972) ↔ Pending :=
  tensor_iff.trans (global_iff.symm.trans reduction)

theorem coverage :
    Optimum ↔ ∃ x : Input, N x = 1 ∧ P₁ x = 7/54 ∧ Diag x ∧ Maximal x ∧
        ∃ j : Fin 210, Protected x j := by
  constructor
  · intro mx
    obtain ⟨x,n,p,dg,q,z⟩ := protected_reference
    refine ⟨x,n,p,dg,?_,z⟩
    intro y ny py
    have le : P₂ y ≤ 89/972 := mx.2 ⟨y,ny,py,rfl⟩
    linarith only [q,le]
  · rintro ⟨x,n,p,dg,mx,j,z⟩
    have lo := mx starState star_data.1.1 star_data.1.2.1
    have q : 89 ≤ 972*P₂ x := by linarith only [lo,star_data.2]
    obtain ⟨k,⟨s,_⟩,_⟩ := regular_price x n p (by linarith only [q]) (critical x n p mx)
    have b := protected_cap x n p dg k s j z
    refine ⟨⟨x,n,p,by linarith only [q,b]⟩,?_⟩
    rintro a ⟨y,ny,py,rfl⟩
    exact (mx y ny py).trans (by linarith only [b])

end Ten
#check Ten.filtered
#print axioms Ten.filtered
#check Ten.reduction
#print axioms Ten.reduction
#check Ten.tensor_reduction
#print axioms Ten.tensor_reduction
#check Ten.coverage
#print axioms Ten.coverage
