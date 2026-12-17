import MAATSO10.Projector
noncomputable section
namespace MAAT
open Matrix
open scoped Matrix

lemma tr_restrict (Z : Four) :
    (restrictRows (op Z) * op Z).trace = weight2 Z := by
  unfold weight2 sqNorm
  refine Finset.sum_congr rfl fun i _ => ?_
  change (restrictRows (op Z) * op Z) i i = _
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [op_sym Z j i]
  by_cases h : core i <;> simp [h,restrictRows,pow_two]

theorem trA2 (Z : Four) :
    (A0*A0*op Z*op Z).trace = 4*weight2 Z := by
  rw [projector_apply,Matrix.smul_mul,Matrix.trace_smul,tr_restrict]; rfl

theorem normA (Z : Four) : sqNorm (A0*op Z) = 4*weight2 Z := by
  have ht (x : Four) : (op x)ᵀ = op x := by ext i j; exact op_sym x j i
  have e (M : Mat) : sqNorm M = (M * Mᵀ).trace := by
    simp only [sqNorm,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.transpose_apply,pow_two]
  rw [e,Matrix.transpose_mul,ht,show A0ᵀ = A0 from ht unitBlade,← mul_assoc,
    Matrix.trace_mul_comm _ A0,← mul_assoc,← mul_assoc,trA2]

theorem trace_bound (Z : Four) :
    |(op Z * op Z * A0).trace| ≤ 2*weight2 Z := by
  let L := A0*op Z
  let M := restrictRows (op Z)
  have he : (op Z*op Z*A0).trace = ∑ i, ∑ j, L i j * M i j := by
    rw [Matrix.trace_mul_cycle]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (L*op Z) i i = _
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [op_sym Z j i]
    by_cases h : core i
    · simp [M,restrictRows,h]
    · have hL : L i j = 0 := by
        simp [L,Matrix.mul_apply,fun k => A0_support i k h]
      rw [hL]; ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (PairIx × PairIx))
    (fun p => L p.1 p.2) (fun p => M p.1 p.2)
  rw [he]
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type (f := fun p : PairIx × PairIx => (L p.1 p.2)^2),Fintype.sum_prod_type (f := fun p : PairIx × PairIx => (M p.1 p.2)^2)] at hcs
  change _ ≤ sqNorm L * weight2 Z at hcs
  rw [show sqNorm L = 4*weight2 Z from normA Z] at hcs
  have hn : 0 ≤ weight2 Z := by unfold weight2 sqNorm; positivity
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ 2*weight2 Z)).mp
  rw [sq_abs]
  linarith only [hcs]

lemma trace_exchange (A B : Mat) :
    ((A*B+B*A)*(A*B+B*A)).trace =
      2*(A*B*A*B).trace + 2*(A*A*B*B).trace := by
  simp only [add_mul,mul_add,Matrix.trace_add,← mul_assoc]
  have h (x y z w : Mat) : (x*y*z*w).trace = (w*x*y*z).trace := by
    rw [Matrix.trace_mul_comm _ w,← mul_assoc,← mul_assoc]
  linarith only [h B A B A,h A B B A,h B A A B,h B B A A]

lemma fourth_coeff (A B : Mat) (h : A*B*A = 0) :
    let tr (M : Mat) := ((M*M)*(M*M)).trace
    tr (A+B) + tr (A-B) - 2*tr A - 2*tr B = 8*(A*A*B*B).trace := by
  have e₁ : (A+B)*(A+B) = (A*A+B*B)+(A*B+B*A) := by noncomm_ring
  have e₂ : (A-B)*(A-B) = (A*A+B*B)-(A*B+B*A) := by noncomm_ring
  have he (M L : Mat) : ((M+L)*(M+L)).trace + ((M-L)*(M-L)).trace =
      2*(M*M).trace + 2*(L*L).trace := by
    simp only [add_mul,mul_add,sub_mul,mul_sub,Matrix.trace_add,Matrix.trace_sub]; ring
  dsimp only
  rw [e₁,e₂,he,trace_exchange,h,zero_mul,Matrix.trace_zero]
  rw [add_mul,mul_add,mul_add,Matrix.trace_add,Matrix.trace_add,Matrix.trace_add,
    Matrix.trace_mul_comm (B*B) (A*A),← mul_assoc (A*A) B B]
  ring

theorem P_second {Z : Four} (hz : Z first = 0) :
    P (unitBlade+Z) + P (unitBlade-Z) - 2*P unitBlade - 2*P Z = 24*N Z-2*weight2 Z := by
  have hn (r : ℝ) : N (unitBlade + r • Z) = 1+r^2*N Z := by
    have hu := unit_data.1
    have hm : (∑ i, unitBlade i * Z i) = 0 := by simp [unit_single,Pi.single_apply,hz]
    simp only [N_coords,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_sq,mul_pow,Finset.sum_add_distrib,
      mul_assoc,← Finset.mul_sum] at hu ⊢
    simp only [mul_left_comm _ r,← Finset.mul_sum,hm,hu]
    ring
  have hp := hn 1
  have hm := hn (-1)
  simp only [one_smul,neg_one_smul,← sub_eq_add_neg,one_pow,neg_sq,one_mul] at hp hm
  have ht := fourth_coeff A0 (op Z) (sandwich hz)
  dsimp only at ht
  rw [trA2] at ht
  have es : op (unitBlade-Z) = A0-op Z := by
    rw [sub_eq_add_neg,op_add,← neg_one_smul ℝ Z,op_scale,neg_one_smul,sub_eq_add_neg]; rfl
  unfold A0 at ht es
  rw [← op_add,← es,trace₄,trace₄,trace₄,trace₄] at ht
  unfold P
  rw [hp,hm,unit_data.1]
  linarith only [ht]
end MAAT
