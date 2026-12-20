import Proof28.Orbit

noncomputable section
namespace PairBox.Free
open Matrix Polynomial
open scoped Matrix ComplexConjugate
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000
def realA (x : PairAmp) : Matrix V V ℂ := Matrix.of fun i j => (edge x i j : ℂ)
def left5 : Matrix V V ℂ := !![3,1,0,0,1;3,-1,0,0,1;2,0,1,1,-1;2,0,-1,1,-1;2,0,0,-2,-1]
def right5 : Matrix V V ℂ :=
  !![5/2,5/2,5/3,5/3,5/3;9/2,-9/2,0,0,0;0,0,1/2,-1/2,0;0,0,1/6,1/6,-1/3;0,0,0,0,0]
def eig5 : V → ℂ := ![25,9,1,1,0]

@[local simp] lemma c2 {α : Type} {n : ℕ} (a : α) (u : Fin (n+2) → α) :
    Matrix.vecCons a u 2 = u 1 := rfl
@[local simp] lemma c3 {α : Type} {n : ℕ} (a : α) (u : Fin (n+3) → α) :
    Matrix.vecCons a u 3 = u 2 := rfl
@[local simp] lemma c4 {α : Type} {n : ℕ} (a : α) (u : Fin (n+4) → α) :
    Matrix.vecCons a u 4 = u 3 := rfl

lemma diag5 : right5 * left5 = diagonal eig5 := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply,Matrix.diagonal_apply]
  simp only [Fin.sum_univ_succ]
  fin_cases i <;> fin_cases j <;>
    norm_num [left5, right5, eig5]

lemma product5 (t : ℝ) (s : t^2=1/18) :
    (18:ℂ) • gram (realA (witness t)) = left5 * right5 := by
  have st : (t:ℂ)^2=1/18 := by rw [← Complex.ofReal_pow,s]; norm_num
  apply Matrix.ext
  intro i j
  simp only [gram, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.conjTranspose_apply,realA,Matrix.of_apply]
  fin_cases i <;> fin_cases j <;>
    simp [witness,edge,left5,right5] <;> ring_nf <;> rw [st] <;> norm_num

lemma changePhase (z : CPair) (u : Vertex (phase z)) :
    ((18:ℂ) • gram (amplitudes z)).charpoly =
    ((18:ℂ) • gram (realA (mag z))).charpoly := by
  obtain ⟨v,h,e⟩ := u
  let d := diagonal (fun i => conj (v i))
  have hd : d * dᴴ = 1 := by
    simp [d, diagonal_mul_diagonal,mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,h]
  have dh := mul_eq_one_comm.mp hd
  have remove : realA (mag z) = d * amplitudes z * d := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    change (edge (mag z) i j : ℂ) = _
    rw [← phase_remove z v h e]
    ring
  have gg : gram (realA (mag z)) = d * gram (amplitudes z) * dᴴ := by
    rw [remove,gram,conjTranspose_mul,conjTranspose_mul,gram]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc d dᴴ,hd,one_mul]
  rw [gg,← smul_mul_assoc,← mul_smul_comm, charpoly_mul_comm,← Matrix.mul_assoc,dh,one_mul]

lemma changeOrder (x : PairAmp) (p : G) :
    ((18:ℂ) • gram (realA x)).charpoly = ((18:ℂ) • gram (realA (rel x p))).charpoly := by
  have e : (18:ℂ) • gram (realA (rel x p)) =
      reindex p.symm p.symm ((18:ℂ) • gram (realA x)) := by
    ext i j
    simp [realA,gram,Matrix.mul_apply,edge_rel]
    exact Equiv.sum_comp p (fun k => (edge x (p i) k : ℂ) * edge x (p j) k)
  rw [e,charpoly_reindex]

theorem pair_spectrum (z : CPair) (h : Feasible (mag z)) (v : cv z = 89/972) :
    ((18:ℂ) • gram (amplitudes z)).charpoly =
      ∏ i : V, (Polynomial.X - C (eig5 i)) := by
  obtain ⟨⟨p,hp⟩,u⟩ := (complex_iff z h).mp v
  rw [changePhase z u,changeOrder (mag z) p,hp,product5 _ (Real.sq_sqrt (by norm_num)),
    charpoly_mul_comm,diag5,charpoly_diagonal]
end PairBox.Free
