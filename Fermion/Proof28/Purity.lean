import Proof28.Coordinates
noncomputable section
namespace PairBox.Free
open Matrix
open scoped Matrix ComplexConjugate
set_option maxHeartbeats 16000000
set_option maxRecDepth 15000

lemma block_trace (a : Matrix V V ℂ) (b : Matrix Cross Cross ℂ) :
    (fromBlocks a 0 0 b).trace = a.trace + b.trace := by
  simp [trace,Fintype.sum_sum_type]
lemma block_square (z : CPair) :
    ((gammaRaw z)^2).trace = ((gram (amplitudes z))^2).trace +
      4 * (∑ i, mass z i ^ 2) := by
  rw [gram_blocks,sq,fromBlocks_multiply]
  simp [diagonal_mul_diagonal,block_trace,trace_diagonal,Fintype.sum_prod_type,sq,
    Finset.mul_sum]

lemma norm_product (x : ℂ) : ((‖x‖:ℂ)^2) = x*conj x := by
  rw [← Complex.ofReal_pow,Complex.sq_norm,Complex.mul_conj]

lemma raw_trace (z : CPair) : (gammaRaw z).trace = 6 * (N (mag z) : ℂ) := by
  rw [gram_blocks,block_trace,trace_diagonal,Fintype.sum_prod_type]
  simp only [gram,trace,diag_apply,Matrix.mul_apply,conjTranspose_apply]
  simp [amplitudes,mass,N,mag,Fin.sum_univ_succ,
    ← Complex.mul_conj,Complex.sq_norm]
  ring

lemma raw_square (z : CPair) :
    ((gammaRaw z)^2).trace = (cw z : ℂ) + 4*(D (mag z) : ℂ) - 2*(N (mag z) : ℂ)^2 := by
  rw [block_square, pow_two (gram (amplitudes z))]
  simp only [gram,trace,diag_apply,Matrix.mul_apply,conjTranspose_apply]
  simp [amplitudes,mass,D,N,mag,
    degree,cw,hafC,Fin.sum_univ_succ,← Complex.mul_conj,Complex.sq_norm]
  ring

theorem normalized_trace (z : CPair) (h : Feasible (mag z)) : (gamma2 z).trace=1 := by
  rw [gamma2,trace_smul,raw_trace,h.1]; norm_num

theorem purity_trace (z : CPair) (h : Feasible (mag z)) :
    ((gamma2 z)^2).trace = (cv z : ℂ) := by
  have d : D (mag z) = 28/27 := by linarith [h.2]
  rw [gamma2,smul_pow,trace_smul,raw_square,d,h.1,cv,smul_eq_mul]
  push_cast
  ring
end PairBox.Free
