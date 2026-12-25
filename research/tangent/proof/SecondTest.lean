import LinearGap

noncomputable section
namespace LinearF
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single Rest BasisF Finset
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 4500000

open Filter Topology Set
theorem slope_min (g v : ℝ → ℝ) (m : ∀ t, g 0 ≤ g t)
    (d : ∀ t, HasDerivAt g (v t) t) (b : ℝ) (h : HasDerivAt v b 0) : 0 ≤ b := by
  have z : v 0 = 0 := (show IsLocalMin g 0 from Eventually.of_forall m).hasDerivAt_eq_zero (d 0)
  by_contra! e
  have lower := h.tendsto_slope_zero_right.eventually (gt_mem_nhds e)
  obtain ⟨r,hr,l⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp lower)
  obtain ⟨t,ht,eq⟩ := exists_hasDerivAt_eq_slope g v hr
    (continuous_iff_continuousAt.mpr (fun x => (d x).continuousAt) |>.continuousOn) (fun x _ => d x)
  have f := l (y:=t) (by rw [Real.dist_eq,sub_zero,abs_of_pos ht.1];exact ht.2) ht.1
  simp only [smul_eq_mul,zero_add,z,sub_zero] at f
  apply f.not_ge
  rw [eq]
  exact mul_nonneg (inv_nonneg.mpr ht.1.le) (div_nonneg (sub_nonneg.mpr (m r)) (sub_nonneg.mpr hr.le))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem second_test (f : E → ℝ) (df : ContDiff ℝ 2 f) (m : ∀ u, f 0 ≤ f u) (u : E) :
    0 ≤ fderiv ℝ (fderiv ℝ f) 0 u u := by
  let L : ℝ → E := fun t => t • u
  have l (t : ℝ) : HasDerivAt L u t := by
    simpa [L] using (hasDerivAt_id' t).smul_const u
  have k : ContDiff ℝ 1 (fderiv ℝ f) := df.fderiv_right (by norm_num)
  let v (t : ℝ) := fderiv ℝ f (L t) u
  have d (t : ℝ) : HasDerivAt (f ∘ L) (v t) t :=
    ((df.differentiable (by norm_num) (L t)).hasFDerivAt).comp_hasDerivAt t (l t)
  have a := (k.differentiable le_rfl (L 0)).hasFDerivAt.comp_hasDerivAt (0:ℝ) (l 0)
  apply slope_min (f ∘ L) v (by simpa [L] using (fun t : ℝ => m (t • u))) d
  simpa only [Function.comp_def,L,zero_smul,map_zero,add_zero,v] using
    a.clm_apply (hasDerivAt_const (0:ℝ) u)

end LinearF
#check LinearF.slope_min
#print axioms LinearF.slope_min
#check LinearF.second_test
#print axioms LinearF.second_test
