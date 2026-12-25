import Connect.Regular
import Connect.Full
noncomputable section
namespace Connect
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89
set_option maxHeartbeats 6000000

/-- After subtracting 9 times the constraint differential, only W and
    its homogeneous normalization remain. -/
theorem derivative_gap (x u : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dn : HasDerivAt (fun t => N (line x u t)) (2*(56/27)) 0) :
    response x u - 9*normalResponse x u =
    9*(deriv (fun t => W (line x u t)) 0 - 4*(56/27)*W x) := by
  have ds := (q_diff (s_quart x u)).hasDerivAt
  have dw := (q_diff (w_quart x u)).hasDerivAt
  have df := (((((dw.add ds).const_mul 9).sub ((dn.pow 2).const_mul 29)).sub
    ((dn.pow 2).const_mul (energy x)))).sub ((ds.sub ((dn.pow 2).const_mul (56/27))).const_mul 9)
  have s : S x = 56/27 := by rw [S_purity,p];norm_num
  have d0 := (q_diff (quartics x u).2).hasDerivAt
  have d1 := ((q_diff (quartics x u).1).hasDerivAt).sub ((dn.pow 2).const_mul (energy x))
  have g : HasDerivAt (fun t => objective x (line x u t)) (response x u) 0 :=
    d1.differentiableAt.hasDerivAt
  have t := (g.sub (d0.const_mul 9)).unique df
  simp only [origin,n,show energy x = 9*(W x+56/27)-29 from by rw [energy,s,n];ring] at t
  unfold normalResponse
  linarith only [t]

theorem wedge_charge (x u : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (q : 58 < 972*P₂ x) (k : ℝ) (eq : ∀ v, response x v = k*normalResponse x v)
    (dn : HasDerivAt (fun t => N (line x u t)) (2*(56/27)) 0)
    (dw : deriv (fun s => W (line x u s)) 0 ≤ 8*W x) (dc : 0 ≤ normalResponse x u) :
    k < 9 ∧ 0 < normalResponse x u ∧ (8/3)*W x ≤ (9-k)*normalResponse x u := by
  have h := derivative_gap x u n p dn
  rw [eq] at h
  have w : 0 < W x := by unfold W;linarith only [Attack91.score x n p,q]
  have e : (8/3)*W x ≤ (9-k)*normalResponse x u := by linarith only [dw,h]
  have c : 0 < normalResponse x u := lt_of_le_of_ne dc (fun v => by
    rw [← v,mul_zero] at e
    linarith only [w,e])
  exact ⟨by by_contra! r; linarith only [e,w,mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr r) dc],c,e⟩

end Connect
#check Connect.derivative_gap
#print axioms Connect.derivative_gap
#check Connect.wedge_charge
#print axioms Connect.wedge_charge
