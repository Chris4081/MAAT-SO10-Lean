import LinearAudit
noncomputable section
namespace Audit
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single Rest BasisF Finset LinearF
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6500000
set_option maxRecDepth 3500


open Filter Topology
def shift (x : Input) (c : Params) := Cut16.move (frame c) x
def vel (x : Input) (c : Params) := fderiv ℝ (shift x) 0 c

theorem shift_zero (x : Input) : shift x 0 = x := by
  rw [shift,frame_id,AffineAttainment.id_move]

theorem real_line (x v : Input) (t : ℝ) : line x v t = x + t • v := by
  funext i
  simp [line,Complex.real_smul]

theorem shift_path (x : Input) (c : Params) (a : ℝ) :
    HasDerivAt (fun t : ℝ => shift x (t • (a • c))) (a • vel x c) 0 := by
  have sm : ContDiff ℝ 2 (shift x) := contDiff_pi.mpr (smooth_coord x)
  have f : HasDerivAt (fun t : ℝ => t • (a • c)) (a • c) 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0:ℝ)).smul_const (a • c)
  have g := ((sm.differentiable (by norm_num) ((0:ℝ) • (a • c))).hasFDerivAt).comp_hasDerivAt 0 f
  simpa only [Function.comp_def,zero_smul,map_smul,vel] using g

theorem drift (x w : Input) (c : Params) (a : ℝ) :
    HasDerivAt (fun t : ℝ => shift (line x w t) (t • (a • c))) (w+a • vel x c) 0 := by
  have g := (shift_path x c a).add ((hasDerivAt_id' (0:ℝ)).smul (shift_path w c a))
  have e : (fun t : ℝ => shift (line x w t) (t • (a • c))) =
      (fun t : ℝ => shift x (t • (a • c))) + (fun t : ℝ => t) • (fun t : ℝ => shift w (t • (a • c))) := by
    funext t
    unfold shift
    rw [transportLine,real_line]
    rfl
  rw [e]
  simpa only [zero_smul,shift_zero,zero_add,add_zero,one_smul,add_comm] using g

theorem tail_limit (x : Input) (k : ℝ) (s : Slope x k)
    (γ : ℝ → Input) (γ0 : γ 0 = x) (v : Input) (h : HasDerivAt γ v 0) :
    Tendsto (fun t : ℝ => (lag x k (γ t)-lag x k x)/t^2) (𝓝[≠] 0)
      (𝓝 (quadratic (lag x k) x v)) := by
  let L := lag x k
  let u := fun t : ℝ => t⁻¹ • (γ t-x)
  have lim : Tendsto u (𝓝[≠] 0) (𝓝 v) := by
    simpa only [u,zero_add,γ0] using h.tendsto_slope_zero
  have c : Continuous (fun z : ℝ × Input => tailQ L x z.2 z.1) := by
    have cl : Continuous L := (lag_smooth x k).continuous
    unfold tailQ quadratic cubic
    simp only [real_line]
    fun_prop
  have g : Tendsto (fun t : ℝ => tailQ L x (u t) t) (𝓝[≠] 0) (𝓝 (quadratic L x v)) := by
    have j := c.continuousAt (x:=(0,v)) |>.tendsto
    have m := j.comp ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).prodMk_nhds lim)
    simpa only [Function.comp_def,tailQ,zero_mul,zero_pow,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,add_zero,id_eq] using m
  apply g.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have z : t ≠ 0 := ht
  have eq : line x (u t) t = γ t := by
    rw [real_line]; unfold u; rw [smul_inv_smul₀ z,add_sub_cancel]
  have e := tailQ_eq _ (lag_smooth x k) x (u t) (lag_quart x x (u t) k) t
  rw [eq,lag_d x k s,mul_zero,add_zero] at e
  change tailQ (lag x k) x (u t) t = _
  rw [e,add_sub_cancel_left,mul_div_cancel_left₀ _ (pow_ne_zero 2 z)]

theorem null_orbit (x : Input) (k : ℝ) (s : Slope x k) (c : Params) (w : Input) (a : ℝ) :
    quadratic (lag x k) x (w + a • vel x c) = quadratic (lag x k) x w := by
  have move (t : ℝ) :
      lag x k (shift (line x w t) (t • (a • c))) = lag x k (line x w t) := by
    have en := energyMove _ (frame_ok (t • (a • c))) (line x w t)
    have nn : N (shift (line x w t) (t • (a • c))) = N (line x w t) :=
      Cut16.norm_preserved _ (frame_ok _) _
    have ss : S (shift (line x w t) (t • (a • c))) = S (line x w t) := by
      rw [S_purity,S_purity,shift,(Cut16.unchanged _ (frame_ok _) _).1]
    unfold lag objective level
    rw [ss,nn,shift,en]
  have g := tail_limit x k s _ (by simp [real_line,shift_zero]) _ (drift x w c a)
  simp_rw [move] at g
  have l : HasDerivAt (fun t : ℝ => line x w t) w 0 := by
    simpa only [one_smul,real_line] using ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add x
  exact tendsto_nhds_unique g (tail_limit x k s _ (by simp [real_line]) _ l)

end Audit
#check Audit.shift_zero
#print axioms Audit.shift_zero
#check Audit.real_line
#print axioms Audit.real_line
#check Audit.shift_path
#print axioms Audit.shift_path
#check Audit.drift
#print axioms Audit.drift
#check Audit.tail_limit
#print axioms Audit.tail_limit
#check Audit.null_orbit
#print axioms Audit.null_orbit
