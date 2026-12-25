import Ten.Four
import Ten.BladeBound
import Ten.SecondBlade
noncomputable section
namespace Ten
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect
open scoped ComplexConjugate
set_option maxHeartbeats 6500000

/-- A one-determinant test. The frame must be natural but need not be sorted. -/
def Protected (x : Input) (j : Fin 210) : Prop :=
  0 < ‖x j‖^2 ∧ 3*disjointMass x j ≤ ‖x j‖^2 ∧ chargeTest x (numbering j).val

theorem upper_blade (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (q : 89 < 972*P₂ x) (k : ℝ) (s : Slope x k)
    (j : Fin 210) (hc : chargeTest x (numbering j).val) :
    bladeWeight x k j * ‖x j‖^2 ≤ 5/3*disjointMass x j := by
  obtain ⟨hl,hu⟩ := weight_lower x n p dg q k s j hc
  have b : 0 < bladeWeight x k j := by linarith only [hl]
  have z : 0 ≤ disjointMass x j := by rw [←mask_disjoint];exact sq_nonneg _
  have top : outsideMass x j ≤ 5/3*bladeWeight x k j := by
    unfold loadR at hu
    linarith only [hu,outsideLe x j]
  have low := (bladeBound x n p dg k s j).trans (mul_le_mul_of_nonneg_right top z)
  apply le_of_mul_le_mul_left _ b
  linarith only [low]

theorem protected_cap (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (k : ℝ) (s : Slope x k)
    (j : Fin 210) (ok : Protected x j) : 972*P₂ x ≤ 89 := by
  obtain ⟨pos,mass,charge⟩ := ok
  by_contra! q
  have z := upper_blade x n p dg q k s j charge
  have lo := (weight_lower x n p dg q k s j charge).1
  linarith only [z,mass,mul_lt_mul_of_pos_right lo pos]

theorem active_bound (x : Input) (n : N x = 1) (p : P₁ x = 7/54) (mx : Maximal x)
    (dg : Diag x) (k : ℝ) (s : Slope x k) (j : Fin 210)
    (pos : 0 < bladeWeight x k j) :
    2*bladeWeight x k j * ‖x j‖^2 ≤ outsideMass x j := by
  have a : 0 ≤ outsideMass x j := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun i _ => by split; exact missing_nonneg _ _ _;exact le_rfl
  have b := mul_le_mul_of_nonneg_left (blade_test x n p mx dg k s j) a
  apply le_of_mul_le_mul_left _ pos
  linarith only [b,bladeBound x n p dg k s j]

theorem protected_tensor (ψ : State) (alt : Alternating ψ) (n : normalized ψ)
    (p : p₁ ψ = 7/54)
    (mx : ∀ φ : State, Alternating φ → normalized φ → p₁ φ = 7/54 → p₂ φ ≤ p₂ ψ)
    (U : Matrix10) (hu : Unitary16.Unitary U)
    (dg : Diag (Cut16.move U (compress ψ))) (j : Fin 210)
    (ok : Protected (Cut16.move U (compress ψ)) j) :
    IsGreatest {q : ℝ | ∃ φ : State, Alternating φ ∧ normalized φ ∧
        p₁ φ = 7/54 ∧ p₂ φ = q} (89/972) := by
  obtain ⟨nx,px,_⟩ := tensor_data ψ alt n p mx
  obtain ⟨k,s,_⟩ := tensor_joint ψ alt n p mx
  have z := protected_cap _ ((Cut16.norm_preserved U hu _).trans nx)
    ((Cut16.unchanged U hu _).1.trans px) dg k (multiplierMove U hu _ k s) j ok
  rw [(Cut16.unchanged U hu _).2,P₂,tensor_compress ψ alt] at z
  constructor
  · exact ⟨tensor (load starState),tensor_alt _,(tensor_norm _ (load_grade starState)).trans
      ((load_norm _).trans star_data.1.1),star_data.1.2.1,
      show P₂ starState = 89/972 from by linarith only [star_data.2]⟩
  · rintro a ⟨φ,hφ,nφ,pφ,rfl⟩
    exact (mx φ hφ nφ pφ).trans (by linarith only [z])

end Ten
#check Ten.upper_blade
#print axioms Ten.upper_blade
#check Ten.protected_cap
#print axioms Ten.protected_cap
#check Ten.active_bound
#print axioms Ten.active_bound
#check Ten.protected_tensor
#print axioms Ten.protected_tensor
