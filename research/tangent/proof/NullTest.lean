import Minimum
noncomputable section
namespace SevenAudit
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 4800000

def gain (x : Input) (k : ℝ) (j : Fin 210) (c : Mix) :=
  ∑ A ∈ through j, output x k j A (c A)

theorem gain_scale (x : Input) (k : ℝ) (j : Fin 210) (c : Mix) (a : ℂ) :
    gain x k j (a • c) = a * gain x k j c := by
  rw [gain,gain,Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  have h : pooled x ((row A).erase j) ((a • c) A) =
      a • pooled x ((row A).erase j) (c A) := by
    simp only [pooled,Pi.smul_apply,smul_assoc,Finset.smul_sum]
  have d : demand x k ((row A).erase j) ((a • c) A) =
      a * demand x k ((row A).erase j) (c A) := by
    simp only [demand,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]
  unfold output
  dsimp only
  rw [h,d,inner_smul_right,inner_smul_right]
  ring

theorem on_kernel (x : Input) (k : ℝ) (j : Fin 210) (c : Mix) (z : ℂ)
    (h : combined x j c z = 0) (t : ℝ) :
    budgetLeft x k j ((t:ℂ) • c) ((t:ℂ) • z) =
      budgetLeft x k j 0 0 - (10/3)*t*(gain x k j c).re := by
  have ht := (join x j).map_smul (t:ℂ) (c,z)
  change combined x j ((t:ℂ) • c) ((t:ℂ) • z) = (t:ℂ) • combined x j c z at ht
  rw [h,smul_zero] at ht
  rw [budgetLeft,budgetLeft,zero_credit,credit,ht,norm_zero,←gain,gain_scale]
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem unbounded (x : Input) (k : ℝ) (j : Fin 210) (c : Mix) (z : ℂ)
    (h : combined x j c z = 0) (a : (gain x k j c).re ≠ 0) (D : ℝ) :
    ∃ c' : Mix, ∃ z' : ℂ, budgetLeft x k j c' z' < D := by
  let t := (budgetLeft x k j 0 0-D+1)*3/10/(gain x k j c).re
  refine ⟨(t:ℂ) • c,(t:ℂ) • z,?_⟩
  rw [on_kernel x k j c z h t]
  have q : t*(gain x k j c).re = (budgetLeft x k j 0 0-D+1)*3/10 :=
    div_mul_cancel₀ _ a
  linarith only [q]

theorem stationary_kernel (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (k : ℝ) (s : Slope x k) (j : Fin 210) (c : Mix) (z : ℂ)
    (h : combined x j c z = 0) : gain x k j c = 0 := by
  rw [gain,←dot x n p dg k s j c z,h,inner_zero_right]

end SevenAudit
#check SevenAudit.gain_scale
#print axioms SevenAudit.gain_scale
#check SevenAudit.on_kernel
#print axioms SevenAudit.on_kernel
#check SevenAudit.unbounded
#print axioms SevenAudit.unbounded
#check SevenAudit.stationary_kernel
#print axioms SevenAudit.stationary_kernel
