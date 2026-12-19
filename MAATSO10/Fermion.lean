import MAATSO10.SharpWedge

/-! Trace-one marginals in the full ordered tensor basis. The wavefunction
on ordered quadruples is the alternating coefficient divided by sqrt 24.
The two matrices below are obtained by summing out three or two indices. -/
noncomputable section
namespace MAAT.Fermion
open Matrix
open scoped Matrix
set_option maxHeartbeats 1300000

def marginal {ι κ : Type} [Fintype κ] (A : ι → κ → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => ∑ k, (A i k / Real.sqrt 24)*(A j k / Real.sqrt 24)

def gamma₁ (x : Four) : Rotation := marginal (slices x)
def gamma₂ (x : Four) : Mat := marginal (Q x)
def purity {ι : Type} [Fintype ι] (A : Matrix ι ι ℝ) := (A*A).trace

lemma marginal_gram {ι κ : Type} [Fintype κ] (A : ι → κ → ℝ) (i j : ι) :
    marginal A i j = gram A i j / 24 := by
  simp only [marginal,Matrix.of_apply,gram,Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [div_mul_div_comm,Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 24)]

lemma marginal_positive {ι κ : Type} [Fintype ι] [Fintype κ] (A : ι → κ → ℝ)
    (v : ι → ℝ) : 0 ≤ ∑ i, ∑ j, v i*marginal A i j*v j := by
  have he : (∑ i, ∑ j, v i*marginal A i j*v j) =
      ∑ k, (∑ i, v i*(A i k / Real.sqrt 24))^2 := by
    simp only [marginal,Matrix.of_apply,pow_two,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=fun (k : κ) (i : ι) =>
      ∑ j, v j * (A j k / Real.sqrt 24) * (v i * (A i k / Real.sqrt 24)))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
  rw [he]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem one (x : Four) : gamma₁ x = (1/4:ℝ) • TM x := by
  ext i j
  simp only [gamma₁,marginal_gram,TM,Matrix.of_apply,T,Matrix.smul_apply,smul_eq_mul]
  ring

theorem two (x : Four) : gamma₂ x = (1/24:ℝ) • (op x * op x) := by
  ext i j
  simp only [gamma₂,marginal_gram,op_sq,Matrix.smul_apply,smul_eq_mul]
  ring

theorem contract (x : Four) : ptr (gamma₂ x) = gamma₁ x := by
  rw [two,one]
  have h : ptr ((1/24:ℝ) • (op x * op x)) = (1/24:ℝ) • ptr (op x * op x) := by
    ext i j
    simp [ptr,Finset.mul_sum]
  rw [h,ptr_op,smul_smul]
  norm_num

theorem normalized (x : Four) (h : N x = 1) :
    (gamma₁ x).trace = 1 ∧ (gamma₂ x).trace = 1 := by
  rw [one,two,Matrix.trace_smul,Matrix.trace_smul,trace_TM,trace₂,h]
  norm_num

theorem purities (x : Four) : 16*purity (gamma₁ x) = sqNorm (T x) ∧
    36*purity (gamma₂ x) = tr4 x := by
  rw [one,two]
  simp only [purity,Matrix.smul_mul,Matrix.mul_smul,Matrix.trace_smul,
    smul_eq_mul,trace_TM2,trace₄]
  constructor <;> ring

theorem defect (x : Four) :
    4*((N x)^2+20*purity (gamma₁ x)-36*purity (gamma₂ x)) =
    3*D x-4*wedgeSq x := by
  have h := exterior_identity x
  unfold P at h
  have hu := (purities x).1
  have hv := (purities x).2
  unfold D at *
  linarith only [h,hu,hv]

theorem equivalence (x : Four) (h : N x = 1) :
    36*purity (gamma₂ x) ≤ 1+20*purity (gamma₁ x) ↔ 4*wedgeSq x ≤ 3*D x := by
  have hd := defect x
  rw [h] at hd
  constructor <;> intro k <;> linarith only [hd,k]

theorem bound (x : Four) (h : N x = 1) :
    36*purity (gamma₂ x) ≤ 1+20*purity (gamma₁ x) :=
  (equivalence x h).mpr (wedge_three_quarters x)

theorem equality (x : Four) (h : N x = 1) :
    36*purity (gamma₂ x) = 1+20*purity (gamma₁ x) ↔ 4*wedgeSq x = 3*D x := by
  have hd := defect x
  rw [h] at hd
  constructor <;> intro k <;> linarith only [hd,k]

end MAAT.Fermion
