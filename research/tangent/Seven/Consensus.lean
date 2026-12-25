import Seven.Scatter

noncomputable section
namespace Seven
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 8500000

/-- Each row first fits a real coefficient separately. A row of zero
    variance is constant in m and carries zero weight in the consensus. -/
def offset (x : Input) (j : Fin 210) :=
  (((occSum x (numbering j).val - 56/27) : ℝ) : ℂ)*conj (x j)

def inertia (x : Input) (A : Finset Orb) :=
  ∑ j ∈ row A, ‖offset x j‖^2

def moment (x : Input) (A : Finset Orb) :=
  ∑ j ∈ row A, (mismatch x 0 j * conj (offset x j)).re

def fit (x : Input) (A : Finset Orb) := -moment x A / inertia x A

theorem inertia_nonneg (x : Input) (A : Finset Orb) : 0 ≤ inertia x A :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem mass_inertia (x : Input) :
    ∑ A ∈ triples, inertia x A = 4*Var x := by
  let f (A : Finset Orb) := ‖load x A‖^2 * (occSum x A - 56/27)^2
  have off : ∀ A : Finset Orb, A.card ≠ 4 → f A = 0 := by
    intro A a; simp [f,load_grade x A a]
  unfold inertia
  rw [double_count,show Var x = ∑ A, f A from rfl,←on_grades f off]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [f,offset,load_at x (numbering j),Equiv.symm_apply_apply,norm_mul,mul_pow,
    Complex.norm_real,Real.norm_eq_abs,sq_abs,Complex.norm_conj,mul_comm]

theorem fit_normal (x : Input) (A : Finset Orb) :
    inertia x A * fit x A = -moment x A := by
  rcases (inertia_nonneg x A).eq_or_lt with h|h
  · have z := (Finset.sum_eq_zero_iff_of_nonneg (s:=row A)
      (f:=fun i => ‖offset x i‖^2) (fun _ _ => sq_nonneg _)).mp h.symm
    rw [←h,zero_mul]
    symm
    apply neg_eq_zero.mpr
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [norm_eq_zero.mp (sq_eq_zero_iff.mp (z j hj)),map_zero,mul_zero,Complex.zero_re]
  exact mul_div_cancel₀ _ h.ne'

theorem square_add (c d : ℂ) (m : ℝ) :
    ‖c + (m:ℂ)*d‖^2 = ‖c‖^2 + 2*m*(c*conj d).re + m^2*‖d‖^2 := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
    Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem polynomial (x : Input) (A : Finset Orb) (m : ℝ) :
    loss x m A = loss x 0 A + 2*m*moment x A + m^2*inertia x A := by
  rw [loss,loss,moment,inertia,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib,
    ←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : mismatch x m j = mismatch x 0 j + (m:ℂ)*offset x j := by
    unfold mismatch alpha offset
    push_cast
    ring
  rw [h,square_add]

theorem row_center (x : Input) (A : Finset Orb) (m : ℝ) :
    loss x m A = loss x (fit x A) A + inertia x A*(m-fit x A)^2 := by
  rw [polynomial,polynomial x A (fit x A),←neg_eq_iff_eq_neg.mpr (fit_normal x A)]
  ring

def independentLoss (x : Input) := ∑ A ∈ triples, loss x (fit x A) A
def disagreement (x : Input) (m : ℝ) :=
  ∑ A ∈ triples, inertia x A * (m-fit x A)^2

theorem split (x : Input) (m : ℝ) :
    ∑ A ∈ triples, loss x m A = independentLoss x + disagreement x m := by
  rw [independentLoss,disagreement,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun A _ => row_center x A m

theorem agreement (x : Input) (n : N x = 1) (dg : Diag x) (pos : 0 < W x) (m : ℝ) :
    disagreement x m = disagreement x (optimal x) + 4*(m-optimal x)^2*Var x := by
  have h := row_fit x n dg pos m
  rw [split,split] at h
  linarith only [h]

theorem sign_identity (x : Input) (n : N x = 1) (dg : Diag x) (pos : 0 < W x) :
    scalarDeficit x = Var x *
      (4*(W x+8/27)*(31/27-W x) - independentLoss x - disagreement x (optimal x)) := by
  rw [row_projection x n dg (optimal x),split,fitted x n dg pos]
  ring

theorem row_agreement (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (k : ℝ) (s : Slope x k)
    (A : Finset Orb) (a : 0 < inertia x A) :
    loss x (fit x A) A = 0 ∧ fit x A = mu k := by
  have e := Seven.row_slope x n p dg k s A
  rw [row_center] at e
  have h := loss_nonneg x (fit x A) A
  have g : (mu k-fit x A)^2 ≤ 0 := nonpos_of_mul_nonpos_right (by linarith only [e,h]) a
  have y := sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm g (sq_nonneg _)))
  exact ⟨by rw [←y];exact Seven.row_slope x n p dg k s A,y.symm⟩

end Seven
#check Seven.inertia_nonneg
#print axioms Seven.inertia_nonneg
#check Seven.mass_inertia
#print axioms Seven.mass_inertia
#check Seven.fit_normal
#print axioms Seven.fit_normal
#check Seven.square_add
#print axioms Seven.square_add
#check Seven.polynomial
#print axioms Seven.polynomial
#check Seven.row_center
#print axioms Seven.row_center
#check Seven.split
#print axioms Seven.split
#check Seven.agreement
#print axioms Seven.agreement
#check Seven.sign_identity
#print axioms Seven.sign_identity
#check Seven.row_agreement
#print axioms Seven.row_agreement
