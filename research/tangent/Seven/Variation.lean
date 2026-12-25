import Seven.Scatter

noncomputable section
namespace Seven
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 8500000

/-- The gap of the actual first derivative, with the normalization of Ten. -/
def variation (x : Input) (k : ℝ) (u : Input) := response x u - k * normalResponse x u

theorem single_variation (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (k : ℝ) (j : Fin 210) (c : ℂ) :
    variation x k (bladeDir j c) = 36*(c*mismatch x (mu k) j).re := by
  let u := bladeDir j c
  obtain ⟨dn,dlevel⟩ := bladeNormal x n p dg j c
  have ds := (q_diff (s_quart x u)).hasDerivAt
  have dw := bladeWedge x j c
  have df := (((((dw.add ds).const_mul 9).sub ((dn.pow 2).const_mul 29)).sub
    ((dn.pow 2).const_mul (energy x)))).sub ((ds.sub ((dn.pow 2).const_mul (56/27))).const_mul 9)
  have ss : S x = 56/27 := by rw [S_purity,p];norm_num
  have d0 := (q_diff (quartics x u).2).hasDerivAt
  have d1 := ((q_diff (quartics x u).1).hasDerivAt).sub ((dn.pow 2).const_mul (energy x))
  have g : HasDerivAt (fun r => objective x (line x u r)) (response x u) 0 :=
    d1.differentiableAt.hasDerivAt
  have e := (g.sub (d0.const_mul 9)).unique df
  simp only [origin,n,show energy x = 9*(W x+56/27)-29 from by rw [energy,ss,n];ring] at e
  change response x u - 9*normalResponse x u = _ at e
  unfold u at e
  rw [dlevel] at e
  rw [variation,dlevel,mismatch,mul_sub c,Complex.sub_re,
    mul_left_comm c (alpha x (mu k) (numbering j).val : ℂ),Complex.re_ofReal_mul,
    mul_comm c (conj (x j))]
  unfold alpha mu
  linarith only [e]

theorem variationSum (x : Input) (k : ℝ) (I : Finset (Fin 210)) (u : Fin 210 → Input) :
    variation x k (∑ j ∈ I, u j) = ∑ j ∈ I, variation x k (u j) := by
  simp only [variation,response,normalResponse,directional_critical _ (smooth_objective x),
    directional_critical _ smooth_level,map_sum,Finset.sum_sub_distrib,Finset.mul_sum]

theorem expand (u : Input) : ∑ j, bladeDir j (u j) = u := by
  funext i
  rw [Finset.sum_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp [bladeDir,bladeUnit]
  intro j _ h
  have d : (numbering i).val ≠ (numbering j).val :=
    fun e => h (numbering.injective (Subtype.ext e)).symm
  simp [bladeDir,bladeUnit,d]

theorem slope_iff (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (k : ℝ) :
    Slope x k ↔ ∀ A ∈ triples, loss x (mu k) A = 0 := by
  constructor
  · exact fun h A _ => Seven.row_slope x n p dg k h A
  intro h u
  apply sub_eq_zero.mp
  change variation x k u = 0
  rw [←expand u,variationSum]
  refine Finset.sum_eq_zero fun j _ => ?_
  obtain ⟨A,a,b⟩ := in_row j
  rw [single_variation x n p dg k,(loss_eq ..).mp (h A a) _ b,mul_zero,Complex.zero_re,mul_zero]

def testDirection (x : Input) (m : ℝ) (A : Finset Orb) :=
  ∑ j ∈ row A, bladeDir j (conj (mismatch x m j))

theorem witness_response (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (k : ℝ) (A : Finset Orb) :
    variation x k (testDirection x (mu k) A) = 36*loss x (mu k) A := by
  rw [testDirection,variationSum,loss,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [single_variation x n p dg k,Complex.conj_mul',←Complex.ofReal_pow,Complex.ofReal_re]

theorem witness_nonzero (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (k : ℝ) (fail : ¬Slope x k) :
    ∃ A ∈ triples, 0 < variation x k (testDirection x (mu k) A) := by
  rw [slope_iff x n p dg k] at fail
  push Not at fail
  obtain ⟨A,ha,hne⟩ := fail
  exact ⟨A,ha,by rw [witness_response x n p dg k];exact mul_pos (by norm_num) ((loss_nonneg _ _ _).lt_of_ne (Ne.symm hne))⟩

end Seven
#check Seven.single_variation
#print axioms Seven.single_variation
#check Seven.variationSum
#print axioms Seven.variationSum
#check Seven.expand
#print axioms Seven.expand
#check Seven.slope_iff
#print axioms Seven.slope_iff
#check Seven.witness_response
#print axioms Seven.witness_response
#check Seven.witness_nonzero
#print axioms Seven.witness_nonzero
