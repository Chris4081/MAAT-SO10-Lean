import Ten.Window
noncomputable section
namespace Ten
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect
open scoped ComplexConjugate
set_option maxHeartbeats 6500000

/-- A polynomial test without any Lagrange multiplier or division by variance. -/
def scalarDeficit (x : Input) : ℝ :=
  (price x + 4/27*W x)^2 +
    4*Var x * (248/729 + 23/27*W x - ‖CPair.make (CPair.polar (load x)) (load x)‖^2)

theorem scalar_expansion (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (k : ℝ) (e : Eqns x k) :
    scalarDeficit x = 4*Var x*(248/729 + (k/9)^2*Var x + G x - Var x) := by
  have a : ‖CPair.make (CPair.polar (load x)) (load x)‖^2 =
      W x - price x + K x := carIdentity x n p dg
  have b := budget x n dg k e
  unfold mu at b
  unfold scalarDeficit G
  rw [a,show price x = 2*((9-k)/9)*Var x - 4/27 * W x from by linarith only [b]]
  ring

theorem scalar_on_stationary (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (k : ℝ) (s : Slope x k) :
    27*scalarDeficit x = 4*Var x*(W x + 8/27)*(89 - 972*P₂ x) := by
  rw [scalar_expansion x n p dg k (of_slope x n p dg k s)]
  linear_combination 4*Var x * exact_threshold x n p dg k s

theorem scalar_equiv (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (k : ℝ) (s : Slope x k) :
    0 ≤ scalarDeficit x ↔ 972*P₂ x ≤ 89 := by
  rw [scalar_expansion x n p dg k (of_slope x n p dg k s)]
  have non : 0 ≤ Var x :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  constructor
  · intro test
    by_contra! h
    have l := necessary x n p dg k s h.le
    have a : 0 < 4*Var x := by
      linarith only [l, gap_nonneg x p dg, mul_nonneg (sq_nonneg (k/9)) non]
    exact h.not_ge ((exact_sign x n p dg k s).mpr (sub_nonneg.mp
      (nonneg_of_mul_nonneg_right test a)))
  · intro h
    exact mul_nonneg (by linarith only [non]) (sub_nonneg.mpr ((exact_sign x n p dg k s).mp h))

theorem universal_suffices
    (test : ∀ x : Input, N x = 1 → P₁ x = 7/54 → Diag x → 0 ≤ scalarDeficit x) :
    Optimum := by
  obtain ⟨_,⟨⟨x,n,p,rfl⟩,mx⟩,lo,_⟩ := global_result.1
  obtain ⟨U,hu,dg,_⟩ := natural_frame x n p
  have c := critical x n p (fun y ny py => mx ⟨y,ny,py,rfl⟩)
  obtain ⟨k,⟨s,_⟩,_⟩ := regular_price x n p (by linarith only [lo]) c
  have n' : N (Cut16.move U x) = 1 := (Cut16.norm_preserved U hu _).trans n
  have p' := (Cut16.unchanged U hu x).1.trans p
  have b := (scalar_equiv _ n' p' dg k (multiplierMove U hu x k s)).mp (test _ n' p' dg)
  rw [(Cut16.unchanged U hu _).2] at b
  have w : P₂ x = 89/972 := by linarith only [lo,b]
  unfold Optimum
  exact w ▸ (show IsGreatest {q : ℝ | ∃ y : Input, N y = 1 ∧ P₁ y = 7/54 ∧ P₂ y = q}
    (P₂ x) from ⟨⟨x,n,p,rfl⟩,mx⟩)

end Ten
#check Ten.scalar_expansion
#print axioms Ten.scalar_expansion
#check Ten.scalar_on_stationary
#print axioms Ten.scalar_on_stationary
#check Ten.scalar_equiv
#print axioms Ten.scalar_equiv
#check Ten.universal_suffices
#print axioms Ten.universal_suffices
