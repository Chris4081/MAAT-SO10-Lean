import SymCheck.Crossing

/-! The derivative of the preconditioned residual is invertible at the
certified root. Only the original contraction test is used. -/
noncomputable section
namespace BranchTransfer
open PairBox Filter
open scoped Topology ContDiff
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000


theorem smooth_mon (l : List (Fin 19)) : ContDiff ℝ ω (mon l) := by
  induction l with
  | nil =>
    change ContDiff ℝ ω (fun _ : X => (1:ℝ))
    exact contDiff_const
  | cons i l ih =>
    change ContDiff ℝ ω (fun x : X => x i * mon l x)
    exact (contDiff_apply ℝ ℝ i).mul ih

theorem smooth_poly (l : Poly) : ContDiff ℝ ω (evalP l) := by
  induction l with
  | nil =>
    change ContDiff ℝ ω (fun _ : X => (0:ℝ))
    exact contDiff_const
  | cons p l ih =>
    obtain ⟨a,s⟩ := p
    change ContDiff ℝ ω (fun x : X => (a:ℝ)*mon s x+evalP l x)
    exact (contDiff_const.mul (smooth_mon s)).add ih

theorem smooth_row (l : Row) : ContDiff ℝ ω (evalR l) := by
  induction l with
  | nil =>
    change ContDiff ℝ ω (fun _ : X => (0:ℝ))
    exact contDiff_const
  | cons p l ih =>
    obtain ⟨a,s⟩ := p
    change ContDiff ℝ ω (fun x : X => (a:ℝ)*evalP s x+evalR l x)
    exact (contDiff_const.mul (smooth_poly s)).add ih

theorem smooth_step (R : Fin 19 → Row) (d : ℕ) : ContDiff ℝ ω (step R d) :=
  contDiff_pi.mpr fun i => (smooth_row (R i)).div_const (d:ℝ)

theorem local_inverse {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] {f : E → E} {x : E}
    (h : ContDiffAt ℝ ω f x) {f' : E →L[ℝ] E} (hd : HasFDerivAt f f' x)
    (inj : ∀ v, f' v = 0 → v = 0) :
    ∃ g : E → E, ContDiffAt ℝ ω g (f x) ∧ g (f x) = x ∧
      ∀ᶠ y in 𝓝 (f x), f (g y) = y := by
  have kinj : LinearMap.ker f'.toLinearMap = ⊥ := LinearMap.ker_eq_bot'.mpr inj
  have surj := LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp
    (LinearMap.ker_eq_bot.mp kinj))
  let e := ContinuousLinearEquiv.ofBijective f' kinj surj
  have de : HasFDerivAt f (e : E →L[ℝ] E) x := hd
  have n : (1 : WithTop ℕ∞) ≤ ω := by simp
  exact ⟨h.localInverse de n,h.to_localInverse de n,h.localInverse_apply_image de n,
    (h.hasStrictFDerivAt' de n).eventually_right_inverse⟩

theorem invert_step (R : Fin 19 → Row) (d : ℕ) (hd : 0<d)
    (test : ∀ i, 2*sizeR (R i) < d)
    (u : X) (hu : ‖u‖ ≤ 1) (fixed : ∀ i, d*u i = evalR (R i) u) :
    ∃ g : X → X, ContDiffAt ℝ ω g 0 ∧ g 0 = u ∧
      ∀ᶠ y in 𝓝 (0:X), g y - step R d (g y) = y := by
  have pos : (0:ℝ)<d := by exact_mod_cast hd
  have bound (i : Fin 19) : (sizeR (R i):ℝ) ≤ d/2 := by
    have a : (2:ℝ)*sizeR (R i)<d := by exact_mod_cast test i
    linarith
  let f := step R d
  have eq : f u = u := by
    funext i
    exact (div_eq_iff pos.ne').mpr ((fixed i).symm.trans (mul_comm _ _))
  have interior : ‖u‖ < 1 := by
    apply lt_of_le_of_lt _ (show (1:ℝ)/2 < 1 by norm_num)
    rw [← eq]
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)).mpr
    intro i
    simp only [f,step,Real.norm_eq_abs,abs_div,abs_of_pos pos]
    apply (div_le_iff₀ pos).mpr
    exact ((rowGood _).1 u hu).trans ((bound i).trans (by linarith))
  have lip : ∀ᶠ x in 𝓝 u, ‖f x-f u‖ ≤ 1/2*‖x-u‖ := by
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds interior)] with x hx
    apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ (1:ℝ)/2*‖x-u‖)).mpr
    intro i
    simp only [f,step,Pi.sub_apply,Real.norm_eq_abs,← sub_div,abs_div,abs_of_pos pos]
    apply (div_le_iff₀ pos).mpr
    apply ((rowGood (R i)).2 x u (le_of_lt (show ‖x‖ < 1 from hx)) hu).trans
    exact (mul_le_mul_of_nonneg_right (bound i) (norm_nonneg _)).trans (by exact le_of_eq (by ring))
  have cf : ContDiffAt ℝ ω f u := (smooth_step R d).contDiffAt
  have df := (cf.differentiableAt (by simp)).hasFDerivAt
  have dc := (hasFDerivAt_id (𝕜 := ℝ) u).sub df
  have ne := df.le_of_lip' (by norm_num : (0:ℝ) ≤ 1/2) lip
  have inj (v : X) (e : (ContinuousLinearMap.id ℝ X - fderiv ℝ f u) v = 0) : v=0 := by
    have ve : v = fderiv ℝ f u v := sub_eq_zero.mp e
    have l := (fderiv ℝ f u).le_of_opNorm_le ne v
    rw [← ve] at l
    exact norm_eq_zero.mp (by linarith [norm_nonneg v])
  have result := local_inverse (contDiffAt_id.sub cf) dc inj
  have zero : id u - f u = 0 := sub_eq_zero.mpr eq.symm
  rw [zero] at result
  exact result

theorem small (i : Fin 19) : 2*sizeR (matrix i) < den := by
  fin_cases i
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
  · exact pass4
  · exact pass5
  · exact pass6
  · exact pass7
  · exact pass8
  · exact pass9
  · exact pass10
  · exact pass11
  · exact pass12
  · exact pass13
  · exact pass14
  · exact pass15
  · exact pass16
  · exact pass17
  · exact pass18

end BranchTransfer

#print axioms BranchTransfer.invert_step
