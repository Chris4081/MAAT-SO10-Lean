import JointHessian

noncomputable section
namespace FrameBudget
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single Rest BasisF Finset LinearF Audit
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 600000
set_option maxRecDepth 4500

open scoped Matrix Matrix.Norms.Operator
open NormedSpace
/-- Derivative of the orbital objective, linear in the infinitesimal rotation. -/
def force (x : Input) := fderiv ℝ (objectiveF x) 0
def response (x : Input) : Params →L[ℝ] Input →L[ℝ] ℝ := (fderiv ℝ force x).flip
def ambient (x : Input) (U : Mat) := oneMass (Cut16.move U x)

theorem load_smooth (A : Tile) : ContDiff ℝ 2 (fun x : Input => load x A) := by
  by_cases a : A.card = 4
  · have e (x : Input) := load_at x (⟨A,a⟩ : Purity16.Blade)
    simp only at e
    simp_rw [e]
    exact contDiff_apply ℝ ℂ _
  simp_rw [load_grade _ A a]
  exact contDiff_const

theorem mass_smooth : ContDiff ℝ 2 oneMass := by
  unfold oneMass
  apply ContDiff.sum
  intro e _
  unfold Single.term
  by_cases h : (e.1 ∩ e.2).card = 1
  · simp only [if_pos h]
    exact ((load_smooth _).norm_sq ℂ).mul ((load_smooth _).norm_sq ℂ)
  simp only [if_neg h]
  exact contDiff_const

theorem matcoord (x : Input) (k : Fin 210) :
    ContDiff ℝ 2 (fun U : Mat => Cut16.move U x k) := by
  unfold Cut16.move compress Unitary16.act
  apply ContDiff.mul contDiff_const
  apply ContDiff.sum
  intro y _
  apply ContDiff.mul _ contDiff_const
  apply contDiff_prod
  intro i _
  have entry (a b : Orb) : ContDiff ℝ 2 (fun U : Mat => U a b) :=
    (Matrix.entryLinearMap ℝ ℂ a b).toContinuousLinearMap.contDiff
  exact entry _ _

theorem fieldcoord (k : Fin 210) :
    ContDiff ℝ 2 (fun p : Input × Params => Cut16.move (frame p.2) p.1 k) := by
  unfold Cut16.move compress Unitary16.act
  apply ContDiff.mul contDiff_const
  apply ContDiff.sum
  intro y _
  apply ContDiff.mul
  · apply contDiff_prod
    intro i _
    exact (frame_smooth _ _).comp (contDiff_snd : ContDiff ℝ 2 (Prod.snd : Input × Params → Params))
  unfold Purity16.tensor
  apply ContDiff.div_const
  apply contDiff_const.mul
  exact (load_smooth _).comp (contDiff_fst : ContDiff ℝ 2 (Prod.fst : Input × Params → Input))

theorem ambient_smooth (x : Input) : ContDiff ℝ 2 (ambient x) := by
  have t : ContDiff ℝ 2 (fun U : Mat => Cut16.move U x) := contDiff_pi.mpr (matcoord x)
  exact mass_smooth.fun_comp t

theorem field_smooth_aux (f : Input → ℝ) (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (fun x : Input => fderiv ℝ (fun c => f (Cut16.move (frame c) x)) 0) := by
  have t : ContDiff ℝ 2 (fun p : Input × Params => Cut16.move (frame p.2) p.1) :=
    contDiff_pi.mpr fieldcoord
  have q : ContDiff ℝ 2 (Function.uncurry (fun (x : Input) c => f (Cut16.move (frame c) x))) :=
    hf.fun_comp t
  exact q.fderiv (g:=fun _ => 0) contDiff_const (by norm_num)

theorem force_smooth : ContDiff ℝ 1 force := field_smooth_aux oneMass mass_smooth

theorem curve (c : Params) (t : ℝ) :
    HasDerivAt (fun s : ℝ => s • c) c t := by
  simpa only [one_smul] using (hasDerivAt_id' t).smul_const c

theorem chart (c : Params) (t : ℝ) :
    frame (t • c) = (exp ℝ (t • gen c) : Mat) := by
  have h : gen (t • c) = t • gen c := skewMap.map_smul t c
  unfold frame; rw [h]

theorem path_vel (x : Input) (c : Params) :
    HasDerivAt (fun t : ℝ => shift x (t • c)) (vel x c) 0 := by
  simpa only [one_smul] using shift_path x c 1

theorem force_eval (x : Input) (c : Params) :
    force x c = fderiv ℝ oneMass x (vel x c) := by
  have a := ((smooth_total x).differentiable (by norm_num) ((0:ℝ) • c)).hasFDerivAt.comp_hasDerivAt 0 (curve c 0)
  have b := (mass_smooth.differentiable (by norm_num) (shift x ((0:ℝ) • c))).hasFDerivAt.comp_hasDerivAt 0 (path_vel x c)
  simpa only [zero_smul,shift_zero,force] using a.unique b

end FrameBudget
#check FrameBudget.field_smooth_aux
#print axioms FrameBudget.field_smooth_aux
#check FrameBudget.fieldcoord
#print axioms FrameBudget.fieldcoord
#check FrameBudget.matcoord
#print axioms FrameBudget.matcoord
#check FrameBudget.load_smooth
#print axioms FrameBudget.load_smooth
#check FrameBudget.mass_smooth
#print axioms FrameBudget.mass_smooth
#check FrameBudget.ambient_smooth
#print axioms FrameBudget.ambient_smooth
#check FrameBudget.force_smooth
#print axioms FrameBudget.force_smooth
#check FrameBudget.curve
#print axioms FrameBudget.curve
#check FrameBudget.chart
#print axioms FrameBudget.chart
#check FrameBudget.path_vel
#print axioms FrameBudget.path_vel
#check FrameBudget.force_eval
#print axioms FrameBudget.force_eval
