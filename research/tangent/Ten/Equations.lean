import Ten.Occupation
import Ten.Wedge
noncomputable section
namespace Ten
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect
set_option maxHeartbeats 6700000

theorem response_axis (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (i : Orb) :
    response x (axisDir x i) = 36*h x i + 18*w x i - 36*t x i*W x := by
  let u := axisDir x i
  obtain ⟨dn,e⟩ := axisVariation x n p dg i
  have ds := (q_diff (s_quart x u)).hasDerivAt
  have dw := axisWedge x i
  have df := (((((dw.add ds).const_mul 9).sub ((dn.pow 2).const_mul 29)).sub
    ((dn.pow 2).const_mul (energy x)))).sub ((ds.sub ((dn.pow 2).const_mul (56/27))).const_mul 9)
  have s : S x = 56/27 := by rw [S_purity,p];norm_num
  have d0 := (q_diff (quartics x u).2).hasDerivAt
  have d1 := ((q_diff (quartics x u).1).hasDerivAt).sub ((dn.pow 2).const_mul (energy x))
  have g : HasDerivAt (fun z => objective x (line x u z)) (response x u) 0 :=
    d1.differentiableAt.hasDerivAt
  have v := (g.sub (d0.const_mul 9)).unique df
  simp only [origin,n,show energy x = 9*(W x+56/27)-29 from by rw [energy,s,n];ring] at v
  change response x u - 9*normalResponse x u = _ at v
  unfold u at v
  linarith only [v,e]

theorem axis_iff (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (k : ℝ) :
    Eqns x k ↔ ∀ i, response x (axisDir x i) = k*normalResponse x (axisDir x i) := by
  constructor
  · intro eq i
    rw [response_axis x n p dg i,(axisVariation x n p dg i).2]
    linarith only [eq i]
  · intro s i
    have e := s i
    rw [response_axis x n p dg i,(axisVariation x n p dg i).2] at e
    linarith only [e]

theorem of_slope (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (k : ℝ) (s : Slope x k) : Eqns x k :=
  (axis_iff x n p dg k).mpr (fun i => s (axisDir x i))

theorem all_frames (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (k : ℝ) (s : Slope x k) (U : Matrix10) (hu : Unitary16.Unitary U)
    (dg : Diag (Cut16.move U x)) : Eqns (Cut16.move U x) k :=
  of_slope _ ((Cut16.norm_preserved U hu x).trans n) ((Cut16.unchanged U hu x).1.trans p)
    dg k (multiplierMove U hu x k s)

theorem massTrace (x : Input) (n : N x = 1) : ∑ i, t x i = 4 := by
  change ∑ i, ‖take i (load x)‖^2 = _
  rw [trace_take _ (load_grade _),load_norm,show ∑ i, ‖x i‖^2 = 1 from n];norm_num

theorem some_large (x : Input) (n : N x = 1) (dg : Diag x) :
    ∃ i, 14/27 ≤ t x i ∧ 1/2 < t x i := by
  obtain ⟨i,_,top⟩ := Finset.exists_max_image Finset.univ (t x) Finset.univ_nonempty
  have f : ∑ j, t x j^2 ≤ t x i * ∑ j, t x j := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj => by
      rw [sq];exact mul_le_mul_of_nonneg_right (top j hj) (sq_nonneg _)
  unfold Diag at dg
  rw [massTrace x n,dg] at f
  exact ⟨i,by linarith only [f],by linarith only [f]⟩

theorem weight_le (x : Input) (i : Orb) : w x i ≤ W x := by
  rw [wedgeWeight]
  unfold w CPair.inc CPair.wt
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
  unfold CPair.test
  split
  · simp
  · rw [Complex.norm_conj]

theorem large_charge (x : Input) (k : ℝ) (e : Eqns x k) (pos : 0 < W x)
    (i : Orb) (hi : 1/2 < t x i) : 0 < (9-k)*h x i := by
  linarith only [e i,weight_le x i,mul_pos (sub_pos.mpr hi) pos]

theorem unique_axis (x : Input) (n : N x = 1) (dg : Diag x)
    (pos : 0 < W x) (k k' : ℝ) (e : Eqns x k) (e' : Eqns x k') : k = k' := by
  obtain ⟨i,_,hi⟩ := some_large x n dg
  have a : h x i ≠ 0 := (mul_ne_zero_iff.mp (large_charge x k e pos i hi).ne').2
  linarith only [mul_right_cancel₀ a ((e i).trans (e' i).symm)]

theorem large_positive (x : Input) (k : ℝ) (e : Eqns x k) (pos : 0 < W x)
    (cap : k < 9) (i : Orb) (hi : 1/2 < t x i) : 0 < h x i :=
  pos_of_mul_pos_right (large_charge x k e pos i hi) (sub_nonneg.mpr cap.le)

end Ten
#check Ten.response_axis
#print axioms Ten.response_axis
#check Ten.axis_iff
#print axioms Ten.axis_iff
#check Ten.of_slope
#print axioms Ten.of_slope
#check Ten.all_frames
#print axioms Ten.all_frames
#check Ten.massTrace
#print axioms Ten.massTrace
#check Ten.some_large
#print axioms Ten.some_large
#check Ten.weight_le
#print axioms Ten.weight_le
#check Ten.large_charge
#print axioms Ten.large_charge
#check Ten.unique_axis
#print axioms Ten.unique_axis
#check Ten.large_positive
#print axioms Ten.large_positive
