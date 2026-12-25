import Ten.Basic

/- A real scaling of one orbital multiplies precisely the determinants
   containing it by 1+r. In a diagonal basis the tangent lower support of
   S is exact to first order, even when the amplitudes have arbitrary phases. -/
noncomputable section
namespace Ten
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect
set_option maxHeartbeats 6300000

theorem axisVariation (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (i : Orb) :
    HasDerivAt (fun r => N (line x (axisDir x i) r)) (2*t x i) 0 ∧
      normalResponse x (axisDir x i) = 4*h x i := by
  let m := ∑ A : Finset Orb, if i ∈ A then occSum x A * ‖load x A‖^2 else 0
  have off : h x i = m - (56/27)*t x i := by
    unfold h m t
    rw [CPair.occ_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun A _ => ?_
    by_cases hi : i ∈ A <;> simp only [hi,if_true,if_false] <;> ring
  have diag : ∑ j, CPair.occ (load x) j ^ 2 = 56/27 := dg
  have mean : (∑ A, occSum x A * ‖load x A‖^2) = 56/27 := by
    rw [occMoment]
    simpa only [sq] using diag
  have total : (∑ A, ‖load x A‖^2) = 1 := by rw [← EuclideanSpace.norm_sq_eq,load_norm];exact n
  have coeff (r : ℝ) (A : Finset Orb) :
      ‖load (line x (axisDir x i) r) A‖^2 =
        if i ∈ A then (1+r)^2*‖load x A‖^2 else ‖load x A‖^2 := by
    rw [axisLoad]
    by_cases hi : i ∈ A
    · have e : load x A + r • load x A = ((1+r : ℝ) : ℂ)*load x A := by
        rw [Complex.real_smul,Complex.ofReal_add,Complex.ofReal_one]
        ring
      rw [if_pos hi,if_pos hi,e,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    · simp [hi]
  have norm (r : ℝ) : N (line x (axisDir x i) r) = 1 + (2*r+r^2)*t x i := by
    unfold N t
    rw [← load_norm,EuclideanSpace.norm_sq_eq,← total,CPair.occ_sum,Finset.mul_sum,
      ←Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [coeff]
    by_cases hi : i ∈ A <;> simp only [hi,if_true,if_false] <;> ring
  have dr := hasDerivAt_id' (0:ℝ)
  have dn : HasDerivAt (fun r => N (line x (axisDir x i) r)) (2*t x i) 0 := by
    rw [funext norm]
    convert ((((dr.const_mul 2).add (dr.pow 2)).mul_const (t x i)).const_add 1) using 1
    norm_num
  refine ⟨dn,?_⟩
  have low (r : ℝ) : 56/27 + r*(4*m) ≤ S (line x (axisDir x i) r) := by
    let y := line x (axisDir x i) r
    have est : (∑ j, (2*(CPair.occ (load x) j * CPair.occ (load y) j) -
        CPair.occ (load x) j ^ 2)) ≤ ∑ j, CPair.occ (load y) j ^ 2 := by
      refine Finset.sum_le_sum fun j _ => ?_
      linarith only [sq_nonneg (CPair.occ (load y) j - CPair.occ (load x) j)]
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,diag,← occMoment] at est
    rw [S_purity]
    apply le_trans _ (est.trans (Slater.diag_lower y))
    rw [← mean]
    unfold m y
    rw [le_sub_iff_add_le]
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun A _ => ?_
    rw [coeff]
    by_cases hi : i ∈ A
    · rw [if_pos hi,if_pos hi]
      have pos : 0 ≤ occSum x A := Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith only [mul_nonneg (mul_nonneg (sq_nonneg r) pos) (sq_nonneg ‖load x A‖)]
    · rw [if_neg hi,if_neg hi]
      exact le_of_eq (by ring)
  have df : HasDerivAt (fun r => level (line x (axisDir x i) r))
      (normalResponse x (axisDir x i)) 0 := (q_diff (quartics x (axisDir x i)).2).hasDerivAt
  have dd := df.sub ((((dr.mul_const (4*m)).const_add (56/27))).sub
    ((dn.pow 2).const_mul (56/27)))
  have d := min_deriv (fun r => sub_nonneg.mpr (show
      56/27 + r*(4*m) - (56/27)*N (line x (axisDir x i) r)^2 ≤ level (line x (axisDir x i) r)
      from sub_le_sub (low r) le_rfl)) (by rw [level,S_purity,origin,p]; norm_num) dd
  simp only [origin,n] at d
  linarith only [d,off]

end Ten
#check Ten.axisVariation
#print axioms Ten.axisVariation
