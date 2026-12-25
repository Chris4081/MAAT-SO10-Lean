import Ten.SecondIVT

/- Interpolation on the full real line gives the actual quadratic
   coefficient from the field functional and removes the quartic term. -/
noncomputable section
namespace Ten
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect
set_option maxHeartbeats 6500000

def lag (x : Input) (k : ℝ) (y : Input) := objective x y - k*level y

def quadratic (f : Input → ℝ) (x u : Input) :=
  (f (line x u 1) + f (line x u (-1)))/2 - f x - f u

def cubic (f : Input → ℝ) (x u : Input) :=
  (f (line x u 1) - f (line x u (-1)))/2 - fderiv ℝ f x u

def tailQ (f : Input → ℝ) (x u : Input) (r : ℝ) :=
  quadratic f x u + r*cubic f x u + r^2*f u

theorem lag_smooth (x : Input) (k : ℝ) : ContDiff ℝ 1 (lag x k) := by
  unfold lag
  exact (smooth_objective x).sub (contDiff_const.mul smooth_level)

theorem lag_quart (x y u : Input) (k : ℝ) :
    Quart (fun r => lag x k (line y u r)) (lag x k y) (lag x k u) := by
  simpa only [lag,objective,sub_eq_add_neg,neg_mul] using q_add
    (q_add (quartics y u).1 (q_scale (-energy x) (n_square y u)))
    (q_scale (-k) (quartics y u).2)

theorem lag_d (x : Input) (k : ℝ) (s : Slope x k) (v : Input) :
    fderiv ℝ (lag x k) x v = 0 := by
  have a := (smooth_objective x).differentiable (le_refl _) x
  have b := smooth_level.differentiable (le_refl _) x
  have q := a.hasFDerivAt.sub (b.hasFDerivAt.const_smul k)
  have f : HasFDerivAt (lag x k)
      (fderiv ℝ (objective x) x - k • fderiv ℝ level x) x := q
  rw [f.fderiv,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
    ← directional_critical _ (smooth_objective x), ← directional_critical _ smooth_level]
  exact sub_eq_zero.mpr (s v)

theorem tailQ_eq (f : Input → ℝ) (hf : ContDiff ℝ 1 f) (x u : Input)
    (h : Quart (fun r => f (line x u r)) (f x) (f u)) (r : ℝ) :
    f (line x u r) = f x + r*fderiv ℝ f x u + r^2 * tailQ f x u r := by
  obtain ⟨l,q,c,p⟩ := h
  have d := (poly_deriv p).1.deriv
  rw [directional_critical f hf] at d
  dsimp only at p
  unfold tailQ quadratic cubic
  rw [p,p,p,d]
  ring

theorem tailQ_cont (f : Input → ℝ) (hf : ContDiff ℝ 1 f) (x u v : Input) :
    Continuous (fun z : ℝ × ℝ => tailQ f x (u + (z.1*z.2) • v) z.1) := by
  have cf := hf.continuous
  unfold tailQ quadratic cubic line
  fun_prop

theorem quadratic_deriv (f : Input → ℝ) (hf : ContDiff ℝ 1 f) (x u : Input)
    (h : Quart (fun r => f (line x u r)) (f x) (f u)) :
    HasDerivAt (deriv (fun r => f (line x u r))) (2*quadratic f x u) 0 := by
  apply (poly_deriv (a:=f x) (l:=fderiv ℝ f x u) (c:=cubic f x u) (e:=f u)
    (f:=fun r => f (line x u r)) ?_).2
  intro r
  dsimp only
  rw [tailQ_eq f hf x u h]
  unfold tailQ
  ring


end Ten
#check Ten.lag_smooth
#print axioms Ten.lag_smooth
#check Ten.lag_quart
#print axioms Ten.lag_quart
#check Ten.lag_d
#print axioms Ten.lag_d
#check Ten.tailQ_eq
#print axioms Ten.tailQ_eq
#check Ten.tailQ_cont
#print axioms Ten.tailQ_cont
#check Ten.quadratic_deriv
#print axioms Ten.quadratic_deriv
