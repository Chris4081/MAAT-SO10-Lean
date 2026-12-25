import Ten.Reduction
import Ten.Projection
import Ten.TripleGap
noncomputable section
namespace Ten
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect
open scoped ComplexConjugate
set_option maxHeartbeats 6500000

/-- An exact per-determinant ledger without division, valid even when a mass vanishes. -/
def shortfall (x : Input) (j : Fin 210) :=
  8/3-occSum x (numbering j).val

def rowReserve (x : Input) (j : Fin 210) :=
  2/9+7/9*shortfall x j-loadR x (numbering j).val/2

def netCharge (x : Input) (k : ℝ) (j : Fin 210) :=
  (W x-7/9)*shortfall x j -
    mu k*(5/3*(occSum x (numbering j).val - 56/27) - loadH x (numbering j).val)

def spill (x : Input) (j : Fin 210) :=
  7/9*shortfall x j + crossMass x j/2

theorem reserves (x : Input) (n : N x = 1) (dg : Diag x) (j : Fin 210) :
    0 ≤ rowReserve x j ∧ 0 ≤ spill x j := by
  have b := load_bound x n dg _ (numbering j).property
  have l := (four_window x n dg _ (numbering j).property).2
  have a : 0 ≤ crossMass x j := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => by split;exact missing_nonneg _ _ _;exact le_rfl
  unfold rowReserve spill shortfall
  constructor <;> linarith only [a,b,l]

theorem equalities (x : Input) (k : ℝ) (eq : Eqns x k) (j : Fin 210) :
    5/3*bladeWeight x k j = W x - 2/9 + netCharge x k j + rowReserve x j ∧
    outsideMass x j = 5/3*bladeWeight x k j - netCharge x k j - spill x j := by
  have z := load_eq x _ (numbering j).property k eq
  have o := outsideExact x j
  unfold bladeWeight netCharge rowReserve spill shortfall
  unfold mu loadR at *
  constructor <;> linarith only [z,o]

def remainder (x : Input) (k : ℝ) (j : Fin 210) :=
  bladeWeight x k j * ‖x j‖^2 * rowReserve x j +
    5/3*disjointMass x j*spill x j + 5/3*bladeSlack x k j

def allowance (x : Input) (k : ℝ) (j : Fin 210) :=
  25/27*bladeWeight x k j*(3*disjointMass x j-‖x j‖^2) -
  (bladeWeight x k j*‖x j‖^2 + 5/3*disjointMass x j)*netCharge x k j

theorem coordinate_identity (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (k : ℝ) (eq : Eqns x k) (j : Fin 210) :
    bladeWeight x k j*‖x j‖^2 * ((972*P₂ x-89)/27) + remainder x k j =
    allowance x k j := by
  obtain ⟨f,g⟩ := equalities x k eq j
  have w : 972*P₂ x = 58+27*W x := Attack91.score x n p
  rw [w]
  unfold remainder allowance bladeSlack
  linear_combination - bladeWeight x k j * ‖x j‖^2 * f + 5/3 * disjointMass x j * g

theorem remainder_nonneg (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (k : ℝ) (s : Slope x k) (j : Fin 210)
    (b : 0 ≤ bladeWeight x k j) : 0 ≤ remainder x k j := by
  obtain ⟨r,z⟩ := reserves x n dg j
  have e : 0 ≤ disjointMass x j := by rw [←mask_disjoint]; exact sq_nonneg _
  have d : 0 ≤ bladeSlack x k j := sub_nonneg.mpr (bladeBound x n p dg k s j)
  exact add_nonneg (add_nonneg (mul_nonneg (mul_nonneg b (sq_nonneg _)) r)
    (mul_nonneg (mul_nonneg (by norm_num) e) z)) (mul_nonneg (by norm_num) d)

theorem one_blade (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (k : ℝ) (s : Slope x k) (j : Fin 210)
    (b : 0 < bladeWeight x k j) (a : 0 < ‖x j‖^2)
    (test : allowance x k j ≤ 0) : 972*P₂ x ≤ 89 := by
  have r := remainder_nonneg x n p dg k s j b.le
  have g := coordinate_identity x n p k (of_slope x n p dg k s) j
  by_contra! h
  have pos := mul_pos (mul_pos b a) (show 0 < (972*P₂ x-89)/27 by linarith only [h])
  linarith only [g,r,test,pos]

end Ten
#check Ten.reserves
#print axioms Ten.reserves
#check Ten.equalities
#print axioms Ten.equalities
#check Ten.coordinate_identity
#print axioms Ten.coordinate_identity
#check Ten.remainder_nonneg
#print axioms Ten.remainder_nonneg
#check Ten.one_blade
#print axioms Ten.one_blade
