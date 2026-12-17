import MAATSO10.Nearest
noncomputable section
namespace MAAT

theorem stationary_P {x : Four} (hd : D x = 0) (hp : P x = 0) : fderiv ℝ P x = 0 := by
  let L : Four → ℝ := fun y => 2 * D y
  let W : Four → ℝ := fun y => L y - P y
  have hm : IsLocalMin L x := by
    apply IsMinOn.isLocalMin (s := Set.univ) _ Filter.univ_mem
    intro y _
    change 2 * D x ≤ 2 * D y
    rw [hd]; exact mul_le_mul_of_nonneg_left (D_nonneg _) (by norm_num)
  have hw : IsLocalMin W x := by
    apply IsMinOn.isLocalMin (s := Set.univ) _ Filter.univ_mem
    intro y _
    change 2*D x-P x ≤ 2*D y-P y
    rw [hd,hp,exterior_identity y]
    linarith only [exterior_nonneg y]
  have dl : DifferentiableAt ℝ L x :=
    (poly_smooth (DegreeLE.scale 2 degreeD)).differentiable (by norm_num) x
  have dp : DifferentiableAt ℝ P x :=
    (poly_smooth DegreeLE.quartic).differentiable (by norm_num) x
  have eq := hw.hasFDerivAt_eq_zero (dl.hasFDerivAt.sub dp.hasFDerivAt)
  rw [hm.fderiv_eq_zero,zero_sub,neg_eq_zero] at eq
  exact eq

theorem stationary_V {v : ℝ} {x : Four} (hv : 0 < v) (hx : Orbit v x) (a b l : ℝ) :
    fderiv ℝ (V v a b l) x = 0 := by
  let L : Four → ℝ := fun y => (N y-v^2)^2
  obtain ⟨hn,hd⟩ := (orbit_iff hv x).mp hx
  have hm : IsLocalMin L x := by
    apply IsMinOn.isLocalMin (s := Set.univ) _ Filter.univ_mem
    intro y _
    change (N x-v^2)^2 ≤ (N y-v^2)^2
    rw [hn,sub_self,zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _
  have dl : DifferentiableAt ℝ L x :=
    (poly_smooth (DegreeLE.norm.sub (DegreeLE.const _ _)).sq).differentiable (by norm_num) x
  have dp : DifferentiableAt ℝ P x :=
    (poly_smooth DegreeLE.quartic).differentiable (by norm_num) x
  have dc : DifferentiableAt ℝ C x :=
    (poly_smooth DegreeLE.cube).differentiable (by norm_num) x
  have he := (((dl.hasFDerivAt.const_smul l).add (dp.hasFDerivAt.const_smul a)).add
    (dc.hasFDerivAt.const_smul (b*v))).fderiv
  rw [hm.fderiv_eq_zero,stationary_P hd (on_orbit hx).2.2,orbit_dc hx,smul_zero,
    smul_zero,smul_zero,add_zero,add_zero] at he
  exact he
end MAAT
namespace MAAT

theorem stationary_line {F : Four → ℝ} {x : Four} (hf : ContDiff ℝ 2 F)
    (h : fderiv ℝ F x = 0) (y : Four) : deriv (fun t => F (line x y t)) 0 = 0 := by
  have hc : HasFDerivAt F (0 : Four →L[ℝ] ℝ) (line x y 0) := by
    rw [show line x y 0 = x by simp [line],← h]
    exact (hf.differentiable (by norm_num) x).hasFDerivAt
  have hl : HasDerivAt (line x y) y 0 := by
    simpa only [line,one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const y).const_add x
  exact (hc.comp_hasDerivAt 0 hl).deriv

end MAAT
