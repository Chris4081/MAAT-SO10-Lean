import Connect.Polynomial
import Connect.BlockLaw
import Connect.Gram
import Connect.BlockFinite

noncomputable section
namespace Connect
open FieldHessian Orbit89 Paper16 Purity16
set_option maxHeartbeats 6500000

def residual (u : Input) := margin u + tangentFee u - project u

theorem n_cont : Continuous N := by
  unfold N
  fun_prop

theorem w_cont : Continuous W := by
  have elem (a : Four) : Continuous (fun x : Input => tensorX x a) := by
    unfold tensorX tensor
    apply Continuous.div_const
    apply continuous_const.mul
    change Continuous (fun x : Input =>
      if hs : (supp a).card = 4 then x (numbering.symm ⟨supp a,hs⟩) else 0)
    by_cases h : (supp a).card = 4
    · simp only [dif_pos h]
      exact continuous_apply _
    · simp only [dif_neg h]
      exact continuous_const
  rw [show W = fun x => wedgeSq (tensorX x) from funext W_tensor]
  unfold wedgeSq
  apply Continuous.div_const
  apply continuous_finset_sum
  intro i _
  apply Continuous.pow
  apply Continuous.norm
  unfold antisym Purity16.term copies
  apply continuous_finset_sum
  intro j _
  exact continuous_const.mul ((elem _).mul (elem _))

theorem line_cont (r : ℝ) : Continuous (fun u => line starState u r) := by
  unfold line
  fun_prop

theorem energies_cont : Continuous energy ∧ Continuous level := by
  have s : Continuous S := by
    rw [show S = fun x => 16*P₁ x from funext S_purity]
    exact continuous_const.mul (PairLift.continuous_purity 1)
  exact ⟨(continuous_const.mul (w_cont.add s)).sub (continuous_const.mul (n_cont.pow 2)),
    s.sub (continuous_const.mul (n_cont.pow 2))⟩

theorem residual_cont : Continuous residual := by
  have f (r : ℝ) := energies_cont.1.comp (line_cont r)
  have g (r : ℝ) := energies_cont.2.comp (line_cont r)
  have q : Continuous Q := by
    rw [funext q_formula]
    exact (((f 1).add (f (-1))).div_const 2).sub energies_cont.1
  have l : Continuous A₁ := by
    rw [funext a_formula]
    exact (continuous_const.mul ((g 1).sub (g (-1)))).sub (((g 2).sub (g (-2))).div_const 12)
  have r : Continuous radialSq := by unfold radialSq; fun_prop
  have m : Continuous margin := by
    exact ((continuous_const.mul (n_cont.sub r)).add (continuous_const.mul (l.pow 2))).sub q
  exact (m.add fee_continuous).sub project_continuous

theorem residual_para (u v : Input) : residual (u+v)+residual (u-v) =
    2*residual u + 2*residual v := by
  have hn : N (u+v)+N (u-v) = 2*N u + 2*N v := by
    simp only [N,Pi.add_apply,Pi.sub_apply,norm_add_sq_real,norm_sub_sq_real,
      Finset.sum_add_distrib,Finset.sum_sub_distrib]
    ring
  have hr : radialSq (u+v)+radialSq (u-v) = 2*radialSq u+2*radialSq v := by
    simp only [radialSq,Pi.add_apply,Pi.sub_apply,inner_add_right,inner_sub_right,
      Finset.sum_add_distrib,Finset.sum_sub_distrib]
    ring
  have ha : A₁ (u+v)^2 + A₁ (u-v)^2 = 2*A₁ u^2 + 2*A₁ v^2 := by
    rw [a_linear,sub_eq_add_neg,← neg_one_smul ℝ v,a_linear,a_smul];ring
  unfold residual margin
  linarith only [hn,hr,ha,q_para u v,fee_para u v,projected_law u v]

def FiniteCheck : Prop := ∀ i j : Fin 210 × Bool, residual (axis i + axis j) = 0

theorem margin_nonneg (check : FiniteCheck) (u : Input) (normal : Normal u) : 0 ≤ margin u := by
  have h := finite_zero residual residual_para residual_cont check u
  unfold residual at h
  rw [fee_zero u normal,add_zero] at h
  rw [sub_eq_zero.mp h]
  exact projected_nonneg _
end Connect
#check Connect.n_cont
#print axioms Connect.n_cont
#check Connect.w_cont
#print axioms Connect.w_cont
#check Connect.line_cont
#print axioms Connect.line_cont
#check Connect.energies_cont
#print axioms Connect.energies_cont
#check Connect.residual_cont
#print axioms Connect.residual_cont
#check Connect.residual_para
#print axioms Connect.residual_para
#check Connect.margin_nonneg
#print axioms Connect.margin_nonneg
