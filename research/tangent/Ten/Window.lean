import Ten.Balance
import Ten.VarCap
import Ten.EdgeGap
noncomputable section
namespace Ten
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect
open scoped ComplexConjugate
set_option maxHeartbeats 6500000

theorem abs_k (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (k : ℝ) (s : Slope x k) (q : 89 ≤ 972*P₂ x) : |k| < 67/10 := by
  have v := necessary x n p dg k s q
  have vn : 0 ≤ Var x :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have f := gap_nonneg x p dg
  by_contra! h
  have a := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 67/10) h 2
  rw [sq_abs] at a
  linarith only [v,f,var_cap x n dg,mul_le_mul_of_nonneg_right a vn]

theorem edge_loss (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (q : 89 ≤ 972*P₂ x) :
    18/13 * edgeCost x ≤ G x := by
  have b : 31/27 ≤ W x := by unfold W; linarith only [q, Attack91.score x n p]
  have z := killRange x p dg (7/180) (137/180)
    (fun i => ⟨(uniform_floor x n b i).1.le,(uniform_floor x n b i).2.le⟩)
  unfold G price K
  linarith only [z]

theorem energy_test (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (k : ℝ) (s : Slope x k)
    (test : Var x ≤ 248/729+(k/9)^2*Var x + 18/13*edgeCost x) :
    972*P₂ x ≤ 89 := by
  by_cases q : 89 ≤ 972*P₂ x
  · exact (exact_sign x n p dg k s).mpr (by linarith only [test,edge_loss x n p dg q])
  exact (not_le.mp q).le

theorem window (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (k : ℝ) (s : Slope x k) (q : 89 < 972*P₂ x) :
    |k| < 67/10 ∧ 248/729+(k/9)^2*Var x + 18/13*edgeCost x < Var x ∧
       Var x ≤ 761/1000 :=
  ⟨abs_k x n p dg k s q.le,lt_of_not_ge (fun e => q.not_ge (energy_test x n p dg k s e)),
    var_cap x n dg⟩

theorem tensor_window (ψ : State) (alt : Alternating ψ) (n : normalized ψ)
    (p : p₁ ψ = 7/54)
    (mx : ∀ φ : State, Alternating φ → normalized φ → p₁ φ = 7/54 → p₂ φ ≤ p₂ ψ) :
    ∃ k : ℝ, |k| < 67/10 ∧ Slope (compress ψ) k ∧ Across (compress ψ) k ∧
      ∀ U : Matrix10, Unitary16.Unitary U →
        let x := Cut16.move U (compress ψ)
        Diag x → (∀ j : ℝ, Eqns x j ↔ j = k) ∧
          248/729 + (k/9)^2*Var x + G x ≤ Var x ∧ Var x ≤ 761/1000 ∧
          18/13*edgeCost x ≤ G x := by
  obtain ⟨nx,px,q⟩ := tensor_data ψ alt n p mx
  obtain ⟨k,s,_,eq⟩ := tensor_joint ψ alt n p mx
  obtain ⟨V,hv,dv,_⟩ := natural_frame _ nx px
  have b := abs_k _ ((Cut16.norm_preserved V hv _).trans nx)
    ((Cut16.unchanged V hv _).1.trans px) dv k (multiplierMove V hv _ k s)
    (by rwa [(Cut16.unchanged V hv _).2])
  refine ⟨k,b,s,all_frames _ nx px k s,?_⟩
  intro U hu x dg
  have nx' : N x = 1 := (Cut16.norm_preserved U hu _).trans nx
  have px' : P₁ x = 7/54 := (Cut16.unchanged U hu _).1.trans px
  have qx : 89 ≤ 972*P₂ x := by unfold x; rwa [(Cut16.unchanged U hu _).2]
  exact ⟨(eq U hu dg).1,necessary x nx' px' dg k (multiplierMove U hu _ k s) qx,
    var_cap x nx' dg,edge_loss x nx' px' dg qx⟩

end Ten
#check Ten.abs_k
#print axioms Ten.abs_k
#check Ten.edge_loss
#print axioms Ten.edge_loss
#check Ten.energy_test
#print axioms Ten.energy_test
#check Ten.window
#print axioms Ten.window
#check Ten.tensor_window
#print axioms Ten.tensor_window
