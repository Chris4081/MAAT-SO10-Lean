import OrbitChart
import SecondTest

noncomputable section
namespace LinearF
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single Rest BasisF Finset
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 4500000

def objectiveF (x : Input) (v : Params) : ℝ := oneMass (Cut16.move (frame v) x)
def orbitH (x : Input) : Params →L[ℝ] Params →L[ℝ] ℝ :=
  fderiv ℝ (fderiv ℝ (objectiveF x)) 0

theorem smooth_coord (x : Input) (k : Fin 210) :
    ContDiff ℝ 2 (fun v => Cut16.move (frame v) x k) := by
  unfold Cut16.move compress Unitary16.act
  apply ContDiff.mul contDiff_const
  apply ContDiff.sum
  intro y _
  apply ContDiff.mul _ contDiff_const
  apply contDiff_prod
  exact fun i _ => frame_smooth _ _

theorem smooth_weight (x : Input) (A : Tile) :
    ContDiff ℝ 2 (fun v => ‖load (Cut16.move (frame v) x) A‖^2) := by
  apply ContDiff.norm_sq ℂ
  by_cases a : A.card = 4
  · have e (v : Params) := load_at (Cut16.move (frame v) x) (⟨A,a⟩ : Purity16.Blade)
    simp only at e
    simp_rw [e]
    exact smooth_coord x _
  simp_rw [load_grade _ A a]
  exact contDiff_const

theorem smooth_total (x : Input) : ContDiff ℝ 2 (objectiveF x) := by
  unfold objectiveF oneMass
  apply ContDiff.sum
  intro e _
  unfold Single.term
  by_cases h : (e.1 ∩ e.2).card = 1
  · simp only [if_pos h]
    exact (smooth_weight x e.1).mul (smooth_weight x e.2)
  simp only [if_neg h]
  exact contDiff_const

theorem symmetric (x : Input) (u v : Params) : orbitH x u v = orbitH x v u := by
  have e : IsSymmSndFDerivAt ℝ (objectiveF x) 0 :=
    (smooth_total x).contDiffAt.isSymmSndFDerivAt (by simp)
  exact e u v

def Passing (x : Input) : Prop :=
  fderiv ℝ (objectiveF x) 0 = 0 ∧ ∀ v : Params, 0 ≤ orbitH x v v

theorem required (x : Input) (m : LeastFrame x) : Passing x := by
  have low (v : Params) : objectiveF x 0 ≤ objectiveF x v := by
    unfold objectiveF
    rw [frame_id,AffineAttainment.id_move]
    exact m _ (frame_ok v)
  exact ⟨(show IsLocalMin (objectiveF x) 0 from Filter.Eventually.of_forall low).fderiv_eq_zero,
    second_test _ (smooth_total x) low⟩

theorem descending (x : Input) (v : Params) (e : orbitH x v v < 0) :
    ∃ U : Matrix10, Unitary16.Unitary U ∧ oneMass (Cut16.move U x) < oneMass x := by
  by_contra! h
  exact e.not_ge ((required x h).2 v)

end LinearF
#check LinearF.smooth_coord
#print axioms LinearF.smooth_coord
#check LinearF.smooth_weight
#print axioms LinearF.smooth_weight
#check LinearF.smooth_total
#print axioms LinearF.smooth_total
#check LinearF.symmetric
#print axioms LinearF.symmetric
#check LinearF.required
#print axioms LinearF.required
#check LinearF.descending
#print axioms LinearF.descending
