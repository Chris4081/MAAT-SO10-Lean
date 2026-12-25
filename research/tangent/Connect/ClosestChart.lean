import Connect.ClosestGen
import Hessian.Variation

/- Two real-coordinate charts at the closest orbital representative.
   The chord keeps the radial correction; the rescaled chart removes it. -/
noncomputable section
namespace Connect
open Orbit16 Paper16 Purity16 Orbit89 AffineAttainment FieldHessian
open scoped Matrix InnerProductSpace
set_option maxHeartbeats 4700000

theorem normalizedChord (x y : Input) (n : N x = 1) (m : N y = 1) (ne : y ≠ x) :
    ∃ (d : ℝ) (u : Input), 0 < d ∧ d^2 = (∑ i, ‖y i-x i‖^2) ∧
       N u = 1 ∧ y = line x u d ∧ (∑ i, inner ℝ (x i) (u i)) = -d/2 ∧
       (∀ v : Input, (∑ i, inner ℝ (y i-x i) (v i)) = 0 →
          (∑ i, inner ℝ (u i) (v i)) = 0) := by
  let d := Real.sqrt (∑ i, ‖y i-x i‖^2)
  have f : 0 < ∑ i, ‖y i-x i‖^2 := by
    obtain ⟨i,hi⟩ := not_forall.mp (fun h => ne (funext h))
    have p := Finset.single_le_sum (f:=fun a => ‖y a - x a‖^2)
      (fun a _ => sq_nonneg _) (Finset.mem_univ i)
    exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hi))) p
  have pos : 0 < d := Real.sqrt_pos.mpr f
  have eq : d^2 = ∑ i, ‖y i-x i‖^2 := Real.sq_sqrt f.le
  let u : Input := fun i => d⁻¹ • (y i - x i)
  have id (i : Fin 210) : y i - x i = d • u i := by
    simp only [u,smul_smul,mul_inv_cancel₀ pos.ne',one_smul]
  have nu : N u = 1 := by
    simp only [id,norm_smul,mul_pow,← Finset.mul_sum,Real.norm_eq_abs,sq_abs] at eq
    exact mul_left_cancel₀ (pow_ne_zero 2 pos.ne') (eq.symm.trans (mul_one _).symm)
  have line_eq : y = line x u d := by
    funext i
    rw [line,← Complex.real_smul,← id]
    abel
  refine ⟨d,u,pos,eq,nu,line_eq,?_,?_⟩
  · have ny : (∑ i, ‖x i + d • u i‖^2) = 1 := by
      simpa only [line_eq,N,line,Complex.real_smul] using m
    simp only [norm_add_sq_real,real_inner_smul_right,norm_smul,mul_pow,
      Finset.sum_add_distrib,← Finset.mul_sum,Real.norm_eq_abs,sq_abs] at ny
    unfold N at nu n
    apply mul_left_cancel₀ pos.ne'
    linarith only [ny,n,congrArg (fun t => d^2*t) nu]
  · intro v h
    simp only [u,real_inner_smul_left,← Finset.mul_sum,h,mul_zero]

theorem radial (A : Matrix10) (skew : (Matrix.of A)ᴴ = -(Matrix.of A)) :
    ∑ i, inner ℝ (starState i) (generator A starState i) = 0 := by
  let g (t : ℝ) := Cut16.move (flow A t) starState
  have d (i : Fin 210) : HasDerivAt (fun t => ‖g t i‖^2)
      (2 * inner ℝ (g 0 i) (generator A starState i)) 0 := (generator_derivative A _ i).norm_sq
  have h := HasDerivAt.fun_sum (u:=Finset.univ)
    (A:=fun i t => ‖g t i‖^2) (A':=fun i => 2 * inner ℝ (g 0 i) (generator A starState i))
    (fun i _ => d i)
  have e : (fun t => ∑ i, ‖g t i‖^2) = (fun _ : ℝ => (1:ℝ)) := by
    funext t
    exact (Cut16.norm_preserved _ (flow_unitary A skew t) _).trans star_data.1.1
  rw [e] at h
  have z := h.unique (hasDerivAt_const (0:ℝ) (1:ℝ))
  simp only [g,flow_zero,id_move,← Finset.mul_sum] at z
  linarith only [z]

theorem transversal (x : Input) (n : ∑ i, ‖x i‖^2 = 1) (U : Matrix10)
    (hu : Unitary16.Unitary U)
    (minU : ∀ V : Matrix10, Unitary16.Unitary V →
      (∑ i, ‖Cut16.move U x i - starState i‖^2) ≤ ∑ i, ‖Cut16.move V x i - starState i‖^2)
    (small : (∑ i, ‖Cut16.move U x i - starState i‖^2) < 2) :
    ∃ (s : ℝ) (z : Input), 0 < s ∧ Cut16.move U x = s • (starState + z) ∧
      (∑ i, inner ℝ (starState i) (z i)) = 0 ∧
      (∀ A : Matrix10, (Matrix.of A)ᴴ = -(Matrix.of A) →
        (∑ i, inner ℝ (z i) (generator A starState i)) = 0) ∧
      s^2*(1+∑ i, ‖z i‖^2) = 1 ∧
      (∑ i, ‖Cut16.move U x i - starState i‖^2) = 2*(1-s) := by
  let y := Cut16.move U x
  have ny : (∑ i, ‖y i‖^2) = 1 := (Cut16.norm_preserved U hu x).trans n
  let s := ∑ i, inner ℝ (starState i) (y i)
  have e : (∑ i, ‖y i-starState i‖^2) = 2*(1-s) := by
    simp only [norm_sub_rev (y _) (starState _),norm_sub_sq_real,
      Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,ny,star_data.1.1]
    unfold s
    ring
  change (∑ i, ‖y i-starState i‖^2) < 2 at small
  have p : 0 < s := by linarith only [e,small]
  let z : Input := fun i => s⁻¹ • y i - starState i
  have y_eq : y = s • (starState + z) := by
    funext i
    simp [z,p.ne']
  have h : (∑ i, inner ℝ (starState i) (z i)) = 0 := by
    simp only [z,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
      Finset.sum_sub_distrib,← Finset.mul_sum,star_data.1.1]
    exact sub_eq_zero.mpr (inv_mul_cancel₀ p.ne')
  refine ⟨s,z,p,y_eq,h,?_,?_,e⟩
  · intro A skew
    have d := stationary x U hu minU A skew
    simp only [inner_sub_left,Finset.sum_sub_distrib,radial A skew,sub_zero] at d
    simp only [z,y,inner_sub_left,real_inner_smul_left,Finset.sum_sub_distrib,← Finset.mul_sum,
      radial A skew,d,mul_zero,sub_zero]
  · rw [y_eq] at ny
    simp only [Pi.smul_apply,Pi.add_apply,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
      ← Finset.mul_sum,norm_add_sq_real,Finset.sum_add_distrib,star_data.1.1,h,mul_zero,add_zero] at ny
    exact ny

end Connect
#check Connect.normalizedChord
#print axioms Connect.normalizedChord
#check Connect.radial
#print axioms Connect.radial
#check Connect.transversal
#print axioms Connect.transversal
