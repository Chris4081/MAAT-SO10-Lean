import Connect.CriticalSmooth

/- The normalization constraint is removed by homogeneity. We retain
   the possibly singular first-purity constraint, so the multiplier of
   the objective may vanish. -/
noncomputable section
namespace Connect
open FieldHessian Orbit89 Paper16 Purity16
set_option maxHeartbeats 6000000

def Critical (x : Input) : Prop :=
  ∃ (a b : ℝ), (a,b) ≠ (0,0) ∧ ∀ u : Input,
    a*deriv (fun t => level (line x u t)) 0 +
      b*deriv (fun t => energy (line x u t) - energy x * (N (line x u t))^2) 0 = 0

theorem at_level (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (mx : ∀ y : Input, N y = 1 → P₁ y = 7/54 → P₂ y ≤ P₂ x)
    (y : Input) (ly : level y = 0) : energy y ≤ energy x * N y^2 := by
  rcases (show 0 ≤ N y from Finset.sum_nonneg fun _ _ => sq_nonneg _).eq_or_lt with z|q
  · have b := (uniform y).2.1
    rw [← z] at b ⊢
    simpa using b
  let r := (Real.sqrt (N y))⁻¹
  have m : r^2*N y = 1 := by unfold r;rw [inv_pow,Real.sq_sqrt q.le,inv_mul_cancel₀ q.ne']
  have k : r^4*N y^2 = 1 := by rw [show r^4=(r^2)^2 by ring,← mul_pow,m];ring
  obtain ⟨ny,s,w⟩ := scaling y r
  let v : Input := (r:ℂ) • y
  have nv : N v = 1 := ny.trans m
  have pv : P₁ v = 7/54 := by
    change S y - 56/27*N y^2 = 0 at ly
    change S v = _ at s
    rw [S_purity] at s
    linarith only [s, k,congrArg (fun t => r^4*t) ly]
  have h : energy v ≤ energy x := by
    rw [(fixed_energy v nv pv).1, (fixed_energy x n p).1]
    linarith only [mx v nv pv]
  have e : energy v = r^4*energy y := by unfold energy v;rw [w,s,ny]; ring
  apply le_of_mul_le_mul_left _ (show 0 < r^4 by unfold r;positivity)
  linarith only [h,e,congrArg (fun t => energy x*t) k]

theorem critical (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (mx : ∀ y : Input, N y = 1 → P₁ y = 7/54 → P₂ y ≤ P₂ x) : Critical x := by
  have z := (fixed_energy x n p).2
  have ext : IsLocalExtrOn (objective x) {y | level y = level x} x := by
    right
    filter_upwards [self_mem_nhdsWithin] with y hy
    change level y = level x at hy
    change objective x y ≤ objective x x
    unfold objective
    rw [n]
    linarith only [at_level x n p mx y (hy.trans z)]
  obtain ⟨a,b,ab,e⟩ := ext.exists_multipliers_of_hasStrictFDerivAt_1d
    (smooth_level.hasStrictFDerivAt le_rfl) ((smooth_objective x).hasStrictFDerivAt le_rfl)
  refine ⟨a,b,ab,fun u => ?_⟩
  change a * deriv (fun t => level (line x u t)) 0 +
    b * deriv (fun t => objective x (line x u t)) 0 = 0
  rw [directional_critical level smooth_level, directional_critical (objective x) (smooth_objective x)]
  exact DFunLike.congr_fun e u

end Connect
#check Connect.at_level
#print axioms Connect.at_level
#check Connect.critical
#print axioms Connect.critical
