import DualBound
import Margin
import TwinPairs
import TwinCount
import HessianRest

noncomputable section
namespace Rest
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 8500000

theorem match_cover (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (q : 89 ≤ 972*P₂ x) (ev : EvenSupport x) :
    ∃ f : Equiv.Perm Orb, ∀ A : Finset Orb, load x A ≠ 0 → ∀ i : Fin 5,
      f (finProdFinEquiv (i,(0:Fin 2))) ∈ A ↔ f (finProdFinEquiv (i,(1:Fin 2))) ∈ A := by
  have cov := covered_support x n p q
  exact RestPair.permute x cov (twins x cov ev)

theorem maximal_move (ψ : State) (alt : Alternating ψ)
    (mx : ∀ φ : State, Alternating φ → normalized φ → p₁ φ = 7/54 → p₂ φ ≤ p₂ ψ)
    (U : Matrix10) (hu : Unitary16.Unitary U) : Ten.Maximal (Cut16.move U (compress ψ)) := by
  intro y ny py
  have e : P₂ (compress ψ) = p₂ ψ := by rw [P₂,tensor_compress ψ alt]
  rw [(Cut16.unchanged U hu _).2,e]
  exact mx _ (tensor_alt _) ((tensor_norm _ (load_grade y)).trans ((load_norm _).trans ny)) py

/-- All estimates apply with one multiplier and to all natural frames
    of the same original alternating tensor. -/
theorem tensor (ψ : State) (alt : Alternating ψ) (n : normalized ψ)
    (p : p₁ ψ = 7/54)
    (mx : ∀ φ : State, Alternating φ → normalized φ → p₁ φ = 7/54 → p₂ φ ≤ p₂ ψ) :
    89 ≤ 972*p₂ ψ ∧ 972*p₂ ψ < 90.69808 ∧
    ∃ k : ℝ, -718497/242393 ≤ k ∧ k < 67/10 ∧
      (∃ V : Matrix10, Unitary16.Unitary V ∧ Diag (Cut16.move V (compress ψ))) ∧
      ∀ U : Matrix10, Unitary16.Unitary U →
        let x := Cut16.move U (compress ψ)
        Diag x → orbitalK x = k ∧
          (∃ j, W x ≤ bladeWeight x k j ∧ 0 < bladeWeight x k j ∧ 0 < ‖x j‖^2) ∧
          (∀ v, silent x v → curvature x k v ≤ 0) ∧
          ∀ j, 0 < bladeWeight x k j → 0 < ‖x j‖^2 →
            (bladeResidual x k j ∈ plane x j ↔
              ∀ y ∈ (plane (lowPart x j) j)ᗮ, ⟪y,square x j⟫_ℂ = 0) ∧
            floorCost x k j = 2*disjointMass x j*(bladeWeight x k j*‖x j‖^2)*
              ((972*p₂ ψ-89)/27) + paid x j ∧
            (89 < 972*p₂ ψ → paid x j < estimate x k j) := by
  obtain ⟨nx,px,q⟩ := tensor_data ψ alt n p mx
  have eq : P₂ (compress ψ) = p₂ ψ := by rw [P₂,tensor_compress ψ alt]
  rw [eq] at q
  obtain ⟨k,s,b,natural,all⟩ := tensor_recover ψ alt n p mx
  refine ⟨q,by linarith only [(tensorTight ψ alt n p).2],k,?_,(abs_lt.mp b).2,natural,?_⟩
  · obtain ⟨V,hv,dv⟩ := natural
    rw [←(all V hv dv).2.1]
    exact RestMargin.maximum_floor _ ((Cut16.norm_preserved V hv _).trans nx)
      ((Cut16.unchanged V hv _).1.trans px) dv (maximal_move ψ alt mx V hv)
  intro U hu x dg
  have nu : N x = 1 := (Cut16.norm_preserved U hu _).trans nx
  have pu : P₁ x = 7/54 := (Cut16.unchanged U hu _).1.trans px
  have qu : P₂ x = p₂ ψ := (Cut16.unchanged U hu _).2.trans eq
  have mu : Ten.Maximal x := maximal_move ψ alt mx U hu
  have sk := multiplierMove U hu _ k s
  have read : orbitalK x = k := (all U hu dg).2.1
  obtain ⟨j,hj,hp⟩ := pick x nu dg k
  have w : 0 < W x := by
    have e : 972*P₂ x = 58+27*W x := Attack91.score x nu pu
    linarith only [e,qu,q]
  refine ⟨read,⟨j,hj,w.trans_le hj,hp⟩,fun v => joint x v nu pu dg mu k sk,?_⟩
  intro l b a
  refine ⟨(active x nu pu dg k sk l b a).trans (dual x l),?_,?_⟩
  · rw [Rest.budget x nu pu dg k sk l,qu,paid]
  intro hi
  by_contra! h
  rw [←read] at b h
  exact hi.not_ge (qu ▸ corrected x nu pu dg mu l b a h)

end Rest
#check Rest.match_cover
#print axioms Rest.match_cover
#check Rest.maximal_move
#print axioms Rest.maximal_move
#check Rest.tensor
#print axioms Rest.tensor
