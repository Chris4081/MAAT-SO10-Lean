import ProbeJoint
/- Checked scalar core for the orbital scaling test. -/
noncomputable section
namespace TiltCore
variable {ι : Type} [Fintype ι]

theorem pair_direction (a b : ℝ) : a*b+b*(-a) = 0 := by ring

def pairQ (h : ι → ℝ) (M : ι → ι → ℝ) (i j : ι) :=
  h j ^ 2 * M i i + h i ^ 2 * M j j - 2 * h i * h j * M i j

theorem traceTest (h : ι → ℝ) (M : ι → ι → ℝ)
    (test : ∀ i j, 0 ≤ pairQ h M i j) :
    0 ≤ (∑ i, h i ^ 2) * (∑ i, M i i) -
      ∑ i, ∑ j, h i * h j * M i j := by
  have a : 0 ≤ ∑ i, ∑ j, pairQ h M i j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => test i j
  have e : (∑ i, ∑ j, pairQ h M i j) =
      2 * ((∑ i, h i ^ 2) * (∑ i, M i i) -
        ∑ i, ∑ j, h i * h j * M i j) := by
    unfold pairQ
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib,
      mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  linarith only [a,e]

theorem diagonal_relax (full diag A a err : ℝ)
    (exactQ : full = A - 4*a*err)
    (coarse : diag = A) (ha : 0 ≤ a) (he : 0 ≤ err)
    (test : 0 ≤ full) : 0 ≤ diag := by
  linarith only [exactQ,coarse,test,mul_nonneg ha he]

theorem saddle81 (z : ℝ) (nz : 0 < 4*z+6)
    (eq : 23*z^2-174*z-9=0) :
    -576*(z-1)^2*(2*z+3)/(4*z+6)^3 = -256/27 := by
  have nz3 := pow_ne_zero 3 nz.ne'
  rw [div_eq_iff nz3]
  linarith only [eq,congrArg (fun w : ℝ => z*w) eq]
end TiltCore
#check TiltCore.pair_direction
#print axioms TiltCore.pair_direction
#check TiltCore.traceTest
#print axioms TiltCore.traceTest
#check TiltCore.diagonal_relax
#print axioms TiltCore.diagonal_relax
#check TiltCore.saddle81
#print axioms TiltCore.saddle81
