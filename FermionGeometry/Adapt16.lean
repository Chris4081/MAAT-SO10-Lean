import FermionGeometry.Blocks16
import FermionGeometry.CFFock16
noncomputable section
namespace Adapt16
open CF16
open DeletionFock16 (pair pair_bound)
set_option maxHeartbeats 5500000
abbrev U := Blocks16.U
abbrev O := Blocks16.O
abbrev B := Blocks16.B
abbrev Form := U →ₗ[ℂ] U →ₗ[ℂ] O

-- CE-adapted means the four mixed coefficients vanish in the same frame.
def adapted (D : Basis4 U) (C : Form) (E : O) : Prop :=
  pair E (C (D 0) (D 2)) = 0 ∧ pair E (C (D 0) (D 3)) = 0 ∧
  pair E (C (D 1) (D 2)) = 0 ∧ pair E (C (D 1) (D 3)) = 0

theorem frame (C : Form) (E : O) (hC : skew C) : ∃ D, adapted D C E :=
  VPositive16.frame (by simp)
    (ce (pair E) C) (ce_skew (pair E) hC)

def Cm (D : Basis4 U) (C : Form) : Form :=
  D.toBasis.constr ℂ fun i => D.toBasis.constr ℂ fun j =>
    if (i < 2 ↔ j < 2) then 0 else C (D i) (D j)

theorem apply_cm (D : Basis4 U) (C : Form) (i j : Fin 4) :
    Cm D C (D i) (D j) = if (i < 2 ↔ j < 2) then 0 else C (D i) (D j) := by
  change Cm D C (D.toBasis i) (D.toBasis j) = _
  rw [Cm,Module.Basis.constr_basis,Module.Basis.constr_basis]

theorem skew_cm (D : Basis4 U) (C : Form) (hC : skew C) : skew (Cm D C) := by
  have eq : Cm D C = -(Cm D C).flip := by
    refine D.toBasis.ext fun i => D.toBasis.ext fun j => ?_
    change Cm D C (D i) (D j) = -Cm D C (D j) (D i)
    rw [apply_cm,apply_cm]
    by_cases h : i < 2 ↔ j < 2
    · rw [if_pos h,if_pos h.symm,neg_zero]
    · rw [if_neg h,if_neg (fun e => h e.symm)]
      exact hC _ _
  intro x y
  exact congrArg (fun A : Form => A x y) eq

theorem ce_zero (D : Basis4 U) (C : Form) (E : O) (hC : skew C)
    (hA : adapted D C E) : ce (pair E) (Cm D C) = 0 := by
  obtain ⟨ac,ad,bc,bd⟩ := hA
  refine D.toBasis.ext fun i => D.toBasis.ext fun j => ?_
  change pair E (Cm D C (D i) (D j)) = 0
  rw [apply_cm]
  have ca : pair E (C (D 2) (D 0)) = 0 := by rw [hC,map_neg,ac,neg_zero]
  have da : pair E (C (D 3) (D 0)) = 0 := by rw [hC,map_neg,ad,neg_zero]
  have cb : pair E (C (D 2) (D 1)) = 0 := by rw [hC,map_neg,bc,neg_zero]
  have db : pair E (C (D 3) (D 1)) = 0 := by rw [hC,map_neg,bd,neg_zero]
  fin_cases i <;> fin_cases j
  all_goals
    first
    | rw [if_pos (by decide),map_zero]
    | rw [if_neg (by decide)]
      assumption

theorem pure_zero (D : Basis4 U) (C : Form) : pp D (Cm D C) = 0 := by
  unfold pp
  simp (config := {decide := true}) [apply_cm]

theorem mixed_eq (D : Basis4 U) (C : Form) : mm D (Cm D C) = mm D C := by
  unfold mm
  simp (config := {decide := true}) [apply_cm]

theorem skew_scaled (D : Basis4 U) (C : Form) (hC : skew C) (P M : ℝ) :
    skew ((P:ℂ) • C + ((M-P:ℝ):ℂ) • Cm D C) := by
  intro x y
  simp only [LinearMap.add_apply,LinearMap.smul_apply,hC x y,skew_cm D C hC x y,smul_neg]
  abel

theorem mass (D : Basis4 U) (C : Form) (hC : skew C) (P M : ℝ) :
    CF16.sq B ((P:ℂ) • C + ((M-P:ℝ):ℂ) • Cm D C) =
      P^2 * pp D C + M^2 * mm D C := by
  rw [sq_inv B D, CF16.split D (skew_scaled D C hC P M)]
  have scale (x : O) : (P:ℂ) • x + ((M-P:ℝ):ℂ) • x = (M:ℂ) • x := by
    rw [← add_smul,← Complex.ofReal_add,add_sub_cancel]
  unfold pp mm
  simp (config := {decide := true}) only [LinearMap.add_apply,LinearMap.smul_apply,
    apply_cm,if_true,if_false,smul_zero,add_zero,scale,norm_smul,mul_pow,Complex.norm_real,
    Real.norm_eq_abs,sq_abs]
  ring

theorem bound (D : Basis4 U) (C : Form) (hC : skew C)
    (J : U →ₗ[ℂ] Fock16.V (Fin 6)) (F : U →ₗ[ℂ] O) :
    (CFFock16.z B J F (Cm D C))^2 ≤
      4 * mm D (jf Fock16.C J F) * mm D C := by
  let Q := jf Fock16.C J F
  have h := bound_vol D pair Q (Cm D C) pair_bound
  rw [pure_zero,mixed_eq,Real.sqrt_zero,mul_zero,zero_add] at h
  have t := volume_inv pair (jf_skew Fock16.C J F) (skew_cm D C hC) B D
  have est : (volume pair Q (Cm D C) B).re^2 ≤ mm D Q * mm D C := by
    rw [← sq_abs]
    have hn := (Complex.abs_re_le_norm (volume pair Q (Cm D C) B)).trans (t.le.trans h)
    have h2 := pow_le_pow_left₀ (abs_nonneg _) hn 2
    rwa [mul_pow,Real.sq_sqrt (by unfold mm;positivity),Real.sq_sqrt (by unfold mm;positivity)] at h2
  unfold CFFock16.z
  unfold Q at est
  linarith only [est]

theorem ce_scaled (D : Basis4 U) (C : Form) (E : O) (hC : skew C)
    (hA : adapted D C E) (P M ε : ℝ) (pe : P*ε=1) :
    ce (pair ((ε:ℂ) • E)) ((P:ℂ) • C + ((M-P:ℝ):ℂ) • Cm D C) = ce (pair E) C := by
  ext x y : 2
  have ez : pair E (Cm D C x y) = 0 :=
    congrArg (fun A : U →ₗ[ℂ] U →ₗ[ℂ] ℂ => A x y) (ce_zero D C E hC hA)
  change pair ((ε:ℂ) • E) ((P:ℂ) • C x y + ((M-P:ℝ):ℂ) • Cm D C x y) = pair E (C x y)
  rw [map_smul,LinearMap.smul_apply,map_add,map_smul,map_smul,ez,smul_zero,add_zero,smul_smul,
    mul_comm,← Complex.ofReal_mul,pe,Complex.ofReal_one,one_smul]

theorem z_scaled (D : Basis4 U) (C : Form)
    (J : U →ₗ[ℂ] Fock16.V (Fin 6)) (F : U →ₗ[ℂ] O) (P M : ℝ) :
    CFFock16.z B J F ((P:ℂ) • C + ((M-P:ℝ):ℂ) • Cm D C) =
      P*CFFock16.z B J F C - (P-M)*CFFock16.z B J F (Cm D C) := by
  let Q := jf Fock16.C J F
  have h : volume pair Q ((P:ℂ) • C + ((M-P:ℝ):ℂ) • Cm D C) B =
      (P:ℂ)*volume pair Q C B + ((M-P:ℝ):ℂ)*volume pair Q (Cm D C) B := by
    simp only [volume,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,smul_eq_mul]
    ring
  unfold CFFock16.z
  rw [h,Complex.add_re,Complex.re_ofReal_mul,Complex.re_ofReal_mul]
  unfold Q
  ring


end Adapt16
