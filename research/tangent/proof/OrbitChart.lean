import LinearGap

noncomputable section
namespace LinearF
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single Rest BasisF Finset
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 4500000

open scoped Matrix Matrix.Norms.Operator
open NormedSpace

abbrev Plane := {ij : Orb × Orb // ij.1 < ij.2}
abbrev Params := Plane → ℂ
abbrev Mat := Matrix Orb Orb ℂ

theorem dimension : Module.finrank ℝ Params = 90 := by
  have n : Fintype.card Plane = 45 := by decide
  simp [Params,Module.finrank_pi_fintype,Complex.finrank_real_complex,n]

def gen (x : Params) : Mat := Matrix.of fun i j =>
  if h : i < j then x ⟨(i,j),h⟩
  else if g : j < i then -conj (x ⟨(j,i),g⟩) else 0

def skewMap : Params →ₗ[ℝ] Mat where
  toFun := gen
  map_add' x y := by
    ext i j : 2
    simp only [gen, Matrix.add_apply,Matrix.of_apply]
    split_ifs <;> simp
    ring
  map_smul' t x := by
    ext i j : 2
    simp only [gen, Matrix.smul_apply,Matrix.of_apply]
    split_ifs <;> simp [Complex.real_smul]

theorem skew_gen (x : Params) : gen x ∈ skewAdjoint Mat := by
  rw [skewAdjoint.mem_iff]
  ext i j : 2
  rcases lt_trichotomy i j with h|h|h
  · simp [Matrix.star_apply, gen,h,h.not_gt]
  · subst j; simp [Matrix.star_apply,gen]
  · simp [Matrix.star_apply, gen,h,h.not_gt]

theorem faithful : Function.Injective gen := by
  intro x y e
  funext ij
  obtain ⟨⟨i,j⟩,h⟩ := ij
  simpa [gen,show i < j from h] using congrArg (fun m : Mat => m i j) e

def frame (x : Params) : Matrix10 := fun i j => (exp (𝔸:=Mat) ℝ (gen x)) i j

theorem frame_ok (x : Params) : Unitary16.Unitary (frame x) := by
  have e := (unitary.mem_iff.mp (exp_mem_unitary_of_mem_skewAdjoint ℝ (skew_gen x))).1
  intro i j
  simpa only [frame,Matrix.mul_apply,Matrix.star_apply,Matrix.one_apply,Complex.star_def] using
    congrArg (fun m : Mat => m i j) e

theorem frame_id : frame 0 = AffineAttainment.idFrame := by
  have h : gen 0 = 0 := skewMap.map_zero
  funext i j
  simp only [frame,h,exp_zero,Matrix.one_apply,AffineAttainment.idFrame]

theorem frame_smooth (i j : Orb) : ContDiff ℝ 2 (fun x => frame x i j) := by
  have g : ContDiff ℝ 2 gen := skewMap.toContinuousLinearMap.contDiff
  have e : ContDiff ℝ 2 (exp ℝ : Mat → Mat) := contDiff_iff_contDiffAt.mpr fun x => (exp_analytic (𝕂:=ℝ) x).contDiffAt
  exact (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.contDiff.comp (e.comp g)

end LinearF
#check LinearF.dimension
#print axioms LinearF.dimension
#check LinearF.skew_gen
#print axioms LinearF.skew_gen
#check LinearF.faithful
#print axioms LinearF.faithful
#check LinearF.frame_ok
#print axioms LinearF.frame_ok
#check LinearF.frame_id
#print axioms LinearF.frame_id
#check LinearF.frame_smooth
#print axioms LinearF.frame_smooth
