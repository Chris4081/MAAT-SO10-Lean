import Joint.Chart

/- Recover both the first purity and the ordered eigenvalue sum from the
   actual 210-component input, including equal eigenvalues inside a block. -/
noncomputable section
namespace PairLift
open Purity16 NaturalOrbitals Finset PairBox Paper16 Matrix MovingTrace FieldHessian
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

def diag (x : PairAmp) (a : FieldHessian.A) := degree x (block (slot.symm a))
def topFour := univ.filter fun a : FieldHessian.A => block (slot.symm a) < 2

theorem diagonalized (x : PairAmp) : FieldHessian.T (lift x) = ref (diag x) := by
  ext i j : 1
  obtain ⟨i,rfl⟩ := slot.surjective i
  obtain ⟨j,rfl⟩ := slot.surjective j
  rw [FieldHessian.T,tensorX,Matrix.smul_apply,smul_eq_mul,ref,diagonal_apply]
  simp only [diag,slot.symm_apply_apply,slot.injective.eq_iff]
  exact entry x i j

theorem totalSq (x : PairAmp) : 16 * P₁ (lift x) = 2 * ∑ a, degree x a ^2 := by
  rw [← S_purity,FieldHessian.S,diagonalized,ref,diagonal_mul_diagonal,
    trace_diagonal,Complex.re_sum,← slot.sum_comp]
  simp only [diag,slot.symm_apply_apply,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
  simp [Fin.sum_univ_succ,block]
  ring

theorem four : topFour.card = 4 := by
  have t : topFour = ({0,1,2,3} : Finset Orb).map slot.toEmbedding := by
    ext a
    obtain ⟨i,rfl⟩ := slot.surjective a
    simp [topFour]
    fin_cases i <;> decide
  rw [t,card_map]
  decide

theorem sep (x : PairAmp) (g : gap x) :
    ∀ i ∈ topFour, ∀ j ∉ topFour, diag x j < diag x i := by
  intro i hi j hj
  simp only [topFour,mem_filter,mem_univ,true_and] at hi hj
  unfold diag
  generalize block (slot.symm i) = a at hi ⊢
  generalize block (slot.symm j) = b at hj ⊢
  obtain ⟨_,_,_,_,_⟩ := g
  have ha : a = 0 ∨ a = 1 := by omega
  have hb : b = 2 ∨ b = 3 ∨ b = 4 := by omega
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl|rfl <;> linarith

theorem leading (x : PairAmp) (g : gap x) :
    spectralL 4 (lift x) = 2*(degree x 0 + degree x 1) := by
  obtain ⟨P,p0,_,eq⟩ := principal_path topFour _ _ 0 (diagonalized x) (sep x g)
  have e := eq.self_of_nhds
  rw [p0,four,show line (lift x) 0 0 = lift x by ext; simp [line]] at e
  rw [← e,L,diagonalized,proj,ref,diagonal_mul_diagonal,trace_diagonal,
    Complex.re_sum,← slot.sum_comp]
  simp only [diag,topFour,mem_filter,mem_univ,true_and,slot.symm_apply_apply]
  simp (config := {decide := true}) [Fin.sum_univ_succ,block]
  ring

theorem hessian (x : PairAmp) (g : gap x) (a b c : ℝ) (y : Input) :
    HasDerivAt (deriv (fun r => intrinsic a b c 4 (line (lift x) y r)))
      (HW (lift x) y - 4*a*(2*N y) -
        b*(2*(Z (lift x) y * Z (lift x) y).trace.re + 4*(FieldHessian.T (lift x) * FieldHessian.T y).trace.re) -
        2*c*(2*(proj topFour * FieldHessian.T y).trace.re +
          2*∑ i, ∑ j, MovingTrace.term topFour (diag x) (Z (lift x) y) i j)) 0 := by
  simpa only [four] using intrinsic_second a b c _ _ _ y (diagonalized x) (sep x g)

end PairLift
#print axioms PairLift.diagonalized
#print axioms PairLift.totalSq
#print axioms PairLift.leading
#print axioms PairLift.hessian
