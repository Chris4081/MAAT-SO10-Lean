import Ten.Basic

/- A complementary two-form indexes the two omitted orbitals of an
   eight-form. Use absolute squares only after forming its amplitudes. -/
noncomputable section
namespace Ten
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect
open DeletionFock16 (pair_neg10 square_estimate axis create_axis sq_apply)
set_option maxHeartbeats 6200000

def missing (x : Input) (i j : Orb) := ‖CPair.coeff (load x) i j‖^2

theorem missing_nonneg (x : Input) (i j : Orb) : 0 ≤ missing x i j := sq_nonneg _

theorem missing_sym (x : Input) (i j : Orb) : missing x i j = missing x j i := by
  unfold missing CPair.coeff
  rw [pair_neg10,norm_neg]

theorem missing_diag (x : Input) (i : Orb) : missing x i i = 0 := by
  have z : CPair.coeff (load x) i i = 0 := by
    unfold CPair.coeff
    linear_combination (pair_neg10 (put i (load x)) (put i (load x)))/2
  simp [missing,z]

theorem missing_row (x : Input) (i : Orb) :
    (∑ j, missing x i j) = W x - w x i := by
  have term (j k : Orb) : ‖CPair.test (load x) i j k‖^2 =
      missing x j k - (if j=i then missing x i k else 0) -
        (if k=i then missing x i j else 0) := by
    by_cases hj : j=i
    · subst j
      simp [CPair.test,missing_diag]
    by_cases hk : k=i
    · subst k
      simp [CPair.test,hj,missing_sym x j i]
    simp [CPair.test,hj,hk,missing]
  rw [w_weight,w,CPair.inc,CPair.wt,CPair.wt]
  simp only [term,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rw [Finset.sum_comm (f:=fun j k => if j=i then missing x i k else 0)]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
  unfold missing
  ring

theorem missing_total (x : Input) :
    (∑ i, ∑ j, missing x i j) = 2*W x := by
  rw [w_weight,CPair.wt]
  unfold missing
  ring

theorem missing_bounds (x : Input) (i j : Orb) :
    0 ≤ missing x i j ∧ missing x i j ≤ W x - w x i ∧ w x i ≤ W x := by
  have b := Finset.single_le_sum (f:=missing x i)
    (fun z _ => missing_nonneg x i z) (Finset.mem_univ j)
  rw [missing_row] at b
  exact ⟨missing_nonneg x i j,b,sub_nonneg.mp ((missing_nonneg x i j).trans b)⟩

theorem missing_equations (x : Input) (k : ℝ) (eq : Eqns x k) (i : Orb) :
    2*(9-k)*h x i = 9*((2*t x i-1)*W x + ∑ j, missing x i j) := by
  rw [missing_row]
  linarith only [eq i]

theorem missing_control (y : Space) (i : Orb) :
    (∑ j, ‖CPair.coeff y j i‖^2) ≤ (‖y‖^2-CPair.occ y i)^2 := by
  have b := pow_le_pow_left₀ (norm_nonneg _) (square_estimate y (DeletionFock16.axis i) (by simp [DeletionFock16.axis])) 2
  rw [EuclideanSpace.norm_sq_eq,create_axis,CPair.putnorm] at b
  simp only [sq_apply,create_axis] at b
  exact b

theorem missing_dilation (x : Input) (i j : Orb) (ne : i ≠ j) (s : ℝ) (hs : -1 ≤ s) :
    W x - w x i + s*(W x - w x i - missing x i j) ≤
      (N x - t x i + s*(t x j - CPair.joint (load x) i j))^2 := by
  let r := Real.sqrt (1+s)
  have r2 : r^2 = 1+s := Real.sq_sqrt (by linarith)
  have term (l : Orb) : ‖CPair.coeff (CPair.dil (load x) j r) l i‖^2 =
      (1+s)*missing x i l - (if l=j then s*missing x i j else 0) := by
    rw [CPair.dil_coeff]
    by_cases e : l=j
    · subst l
      rw [if_pos (Or.inl rfl),if_pos rfl,missing_sym x i j]
      unfold missing
      ring
    rw [if_neg (not_or.mpr ⟨e,ne⟩),if_neg e,missing_sym x i l]
    simp [missing,mul_pow,r2]
  have z := missing_control (CPair.dil (load x) j r) i
  simp only [term,Finset.sum_sub_distrib,← Finset.mul_sum,missing_row,
    Finset.sum_ite_eq',Finset.mem_univ,if_true,CPair.dil_norm,CPair.dil_occ,r2,load_norm] at z
  unfold N t
  linarith only [z]

/- Quantitative stability of the row estimate. Its optimal tangent
   need not have parameter at least -1. Inflating the curvature to
   the larger of curvature and slack keeps the test in range. -/
theorem slope_control (g b D : ℝ) (hb : 0 ≤ b)
    (test : ∀ s : ℝ, -1 ≤ s → s*g ≤ D + s^2*b) :
    0 ≤ D ∧ g^2 ≤ 4*D*max b D := by
  let m := max b D
  have hd : 0 ≤ D := by linarith only [test 0 (by norm_num)]
  refine ⟨hd,?_⟩
  have bm : b ≤ m := le_max_left _ _
  have dm : D ≤ m := le_max_right _ _
  have lo : -2*m ≤ g := by linarith only [test (-1) le_rfl,bm,dm]
  rcases (hb.trans bm).eq_or_lt with z|p
  · have gg : g = 0 := by linarith only [test 1 (by norm_num),lo,bm,dm,z]
    rw [gg,← show (0:ℝ) = max b D from z]
    norm_num
  have den : 0 < 2*m := by positivity
  let s := g/(2*m)
  have he : s*(2*m) = g := div_mul_cancel₀ _ den.ne'
  have hs : -1 ≤ s := (le_div_iff₀ den).mpr (by linarith only [lo])
  have on : s^2*m ≤ D := by
    have u := test s hs
    rw [← he] at u
    linarith only [u,mul_le_mul_of_nonneg_left bm (sq_nonneg s)]
  change g^2 ≤ 4*D*m
  rw [← he]
  linarith only [mul_le_mul_of_nonneg_right on p.le]

theorem missing_stability (x : Input) (i j : Orb) (ne : i ≠ j) :
    let A := N x - t x i
    let B := t x j - CPair.joint (load x) i j
    let R := W x - w x i
    let D := A^2 - R
    0 ≤ D ∧ (R - missing x i j - 2*A*B)^2 ≤ 4*D*max (B^2) D := by
  apply slope_control _ _ _ (sq_nonneg _)
  intro s hs
  linarith only [missing_dilation x i j ne s hs]

theorem missing_saturated (x : Input) (i j : Orb) (ne : i ≠ j)
    (sat : W x - w x i = (N x - t x i)^2) :
    missing x i j = (N x - t x i) *
      (N x - t x i - 2*(t x j - CPair.joint (load x) i j)) := by
  have h := (missing_stability x i j ne).2
  rw [sat,sub_self,mul_zero,zero_mul] at h
  have z := sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _))
  linarith only [z]

end Ten
#check Ten.missing_nonneg
#print axioms Ten.missing_nonneg
#check Ten.missing_sym
#print axioms Ten.missing_sym
#check Ten.missing_diag
#print axioms Ten.missing_diag
#check Ten.missing_row
#print axioms Ten.missing_row
#check Ten.missing_total
#print axioms Ten.missing_total
#check Ten.missing_bounds
#print axioms Ten.missing_bounds
#check Ten.missing_equations
#print axioms Ten.missing_equations
#check Ten.missing_control
#print axioms Ten.missing_control
#check Ten.missing_dilation
#print axioms Ten.missing_dilation
#check Ten.slope_control
#print axioms Ten.slope_control
#check Ten.missing_stability
#print axioms Ten.missing_stability
#check Ten.missing_saturated
#print axioms Ten.missing_saturated
