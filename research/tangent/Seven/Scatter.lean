import Seven.Frames

noncomputable section
namespace Seven
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 8500000

open DeletionFock16 (phase pair_formula)

def mismatch (x : Input) (m : ℝ) (j : Fin 210) :=
  bladeContraction x j - (alpha x m (numbering j).val : ℂ)*conj (x j)

def loss (x : Input) (m : ℝ) (A : Finset Orb) :=
  ∑ j ∈ row A, ‖mismatch x m j‖^2

theorem hodge_entry (x : Input) (j : Fin 210) :
    phase (numbering j).valᶜ * gradient6 x (numbering j).valᶜ = bladeContraction x j := by
  rw [←elPair,pair_formula,Finset.sum_eq_single_of_mem (numbering j).valᶜ (Finset.mem_univ _)]
  · rw [bladeLoad,compl_compl,if_pos rfl,mul_one]; rfl
  · intro B _ ne
    have neq : Bᶜ ≠ (numbering j).val := fun he => ne (by rw [← he,compl_compl])
    rw [bladeLoad,if_neg neq,mul_zero]

theorem total_loss (x : Input) (m : ℝ) :
    ∑ A ∈ triples, loss x m A = 4 * residualSq x m := by
  let f (A : Finset Orb) := ‖phase Aᶜ * gradient6 x Aᶜ - (alpha x m A : ℂ)*conj (load x A)‖^2
  have off : ∀ A : Finset Orb, A.card ≠ 4 → f A = 0 := by
    intro A a
    have b : Aᶜ.card ≠ 6 := by
      rw [Finset.card_compl,show Fintype.card Orb = 10 from rfl];omega
    simp [f,gradient6,elGrade x Aᶜ b,load_grade x A a]
  unfold loss
  rw [double_count,show residualSq x m = ∑ A, f A from rfl,←on_grades f off]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [f,hodge_entry,load_at x (numbering j),Equiv.symm_apply_apply,mismatch]

theorem loss_nonneg (x : Input) (m : ℝ) (A : Finset Orb) : 0 ≤ loss x m A :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem loss_eq (x : Input) (m : ℝ) (A : Finset Orb) :
    loss x m A = 0 ↔ ∀ j ∈ row A, mismatch x m j = 0 := by
  simp only [loss,Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _),
    sq_eq_zero_iff,norm_eq_zero]

theorem row_slope (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (k : ℝ) (s : Slope x k) (A : Finset Orb) :
    loss x (mu k) A = 0 := by
  refine (loss_eq _ _ _).mpr fun j _ => ?_
  rw [mismatch,bladeStationarity x n p dg k s]
  unfold bladeWeight alpha mu
  rw [show (9-k)/9 = 1-k/9 by ring,sub_self]

theorem fourfold (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) :
    4*(W x+8/27)*(972*P₂ x-89) =
      27*(4*(Var x - (248/729 + G x)) - ∑ A ∈ triples, loss x 1 A) := by
  rw [total_loss]
  linarith only [universal_sign x n p dg]

theorem row_projection (x : Input) (n : N x = 1) (dg : Diag x) (m : ℝ) :
    scalarDeficit x = Var x*(4*(W x+8/27)*(31/27-W x) - ∑ A ∈ triples, loss x m A)
      + (2*m*Var x-loadPrice x)^2 := by
  rw [total_loss]
  linarith only [residual_square x n dg m]

theorem row_fit (x : Input) (n : N x = 1) (dg : Diag x) (pos : 0 < W x)
    (m : ℝ) : ∑ A ∈ triples, loss x m A =
    (∑ A ∈ triples, loss x (optimal x) A) + 4*(m-optimal x)^2*Var x := by
  rw [total_loss,total_loss,orthogonal x n dg pos]
  ring

theorem row_cap (x : Input) (n : N x = 1) (p : P₁ x = 7/54) (dg : Diag x)
    (m : ℝ) (ok : ∑ A ∈ triples, loss x m A ≤ 4*(W x+8/27)*(31/27-W x)) :
    972*P₂ x ≤ 89 := by
  apply projected_bound x n p dg
  rw [row_projection x n dg m]
  exact add_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ =>
    mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sub_nonneg.mpr ok)) (sq_nonneg _)

end Seven
#check Seven.hodge_entry
#print axioms Seven.hodge_entry
#check Seven.total_loss
#print axioms Seven.total_loss
#check Seven.loss_nonneg
#print axioms Seven.loss_nonneg
#check Seven.loss_eq
#print axioms Seven.loss_eq
#check Seven.row_slope
#print axioms Seven.row_slope
#check Seven.fourfold
#print axioms Seven.fourfold
#check Seven.row_projection
#print axioms Seven.row_projection
#check Seven.row_fit
#print axioms Seven.row_fit
#check Seven.row_cap
#print axioms Seven.row_cap
