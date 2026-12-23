import ProjectionCompatibility.Edges
namespace FullPf
open Matrix Real Set PCT.Profil Filter Topology
noncomputable section
variable {K M : Type*} [RCLike K] [Fintype M] {r k : ℕ}
    {X Y : Space K r M} {D : Matrix M M K} {m s : ℝ}

lemma raw_zero (h : pFun D X = 0) : val D X = 0 := by
  rw [pFun,p_factor] at h
  exact norm_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (by positivity))

lemma p_minimum (h : pFun D X = 0) : IsLocalMin (pFun D) X :=
  Eventually.of_forall fun _ => h.trans_le (norm_nonneg _)

theorem zero_differentiable (h : pFun D X = 0) :
    DifferentiableAt ℝ (pFun D) X ↔ diff D X = 0 := by
  have he : pFun (r:=r) D = fun x => (2:ℝ)^r * ‖val D x‖ := funext fun _ => p_factor _ _
  have hn := raw_zero h
  have h0 : HasFDerivAt (fun x => ‖val D x‖) (0 : Space K r M →L[ℝ] ℝ) X ↔
      HasFDerivAt (val D) (0 : Space K r M →L[ℝ] K) X := by
    simp only [hasFDerivAt_iff_isLittleO_nhds_zero,hn,norm_zero,sub_zero,
      ContinuousLinearMap.zero_apply,Asymptotics.isLittleO_norm_left]
  constructor
  · intro hd
    have hz := hd.hasFDerivAt
    rw [(p_minimum h).hasFDerivAt_eq_zero hz,he] at hz
    have ht := hz.const_mul ((2:ℝ)^r)⁻¹
    simp only [inv_mul_cancel_left₀ (by positivity : (2:ℝ)^r ≠ 0),smul_zero] at ht
    have eq := ((dval D X).restrictScalars ℝ).unique (h0.mp ht)
    ext Y
    exact DFunLike.congr_fun eq Y
  · intro hd
    have ht := (dval D X).restrictScalars ℝ
    rw [hd] at ht
    rw [he];exact (h0.mpr ht).differentiableAt.const_mul _

lemma wave_le (h : Valid k s) : s ≤ timeAt k s := by
  obtain ⟨ht,_,he⟩ := wave_at h
  apply he.ge.trans
  have hp := sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2,pi_pos])
  have hc := cos_nonneg_of_mem_Icc (x:=timeAt k s) ⟨by linarith [ht.1,pi_pos],ht.2⟩
  exact (mul_le_of_le_one_right hp (pow_le_one₀ hc (cos_le_one _))).trans (sin_le ht.1)

theorem zero_bound (hr : 0 < r) (hs : Selected D r m)
    (hx : ‖X‖ = 1) (hz : pFun D X = 0) (hy : ‖Y‖ = 1) :
    pFun D Y ≤ m * L r * angle X Y := by
  have hh := distance_lower (index_add hr) hs hx hy
  rw [normalized hs.pos D X,hz,zero_div,time_zero,zero_sub,abs_neg] at hh
  have he := (wave_le (show Valid (idx r) (f (idx r) D m Y) from
    ⟨f_nonneg _ _ hs.pos _,f_bound (index_add hr) hs hy⟩)).trans
      ((le_abs_self _).trans hh)
  rw [normalized hs.pos] at he
  rw [mul_comm];exact (div_le_iff₀ (mul_pos hs.pos (L_pos r))).mp he

/-- Infimum of nonnegative pointwise bounds on some projective ball.
Equivalent to the upper metric slope. -/
def boundsAt (D : Matrix M M K) (X : Space K r M) : Set ℝ :=
  {b | 0 ≤ b ∧ ∃ δ > 0, ∀ Y : Space K r M, ‖Y‖ = 1 → angle X Y < δ →
    |pFun D Y - pFun D X| ≤ b * angle X Y}
def localSlope (D : Matrix M M K) (F : Matrix (Rows r) M K) := sInf (boundsAt D (pack F))

lemma slope_upper (hr : 0 < r) (hs : Selected D r m) (hx : ‖X‖ = 1) (hz : pFun D X = 0) :
    m * L r ∈ boundsAt D X := by
  refine ⟨(mul_pos hs.pos (L_pos r)).le,1,one_pos,fun Y hy _ => ?_⟩
  rw [hz,sub_zero,abs_of_nonneg (show 0 ≤ pFun D Y from norm_nonneg _)]
  exact zero_bound hr hs hx hz hy

lemma wave_limit (k : ℕ) :
    Tendsto (fun t => |wave k t| / t) (𝓝[>] 0) (𝓝 1) := by
  have h : Tendsto (fun t => t⁻¹ * wave k t) (𝓝[>] 0) (𝓝 1) := by
    simpa [wave] using (curve k 0).tendsto_slope_zero_right
  have hh := h.abs
  rw [abs_one] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [abs_mul,abs_inv,abs_of_pos ht,div_eq_inv_mul]

theorem zero_sharp (hr : 0 < r) (hs : Selected D r m) :
    ∃ F ∈ level D r 0, ¬ DifferentiableAt ℝ (pFun D) (pack F) ∧
      localSlope D F = m * L r := by
  obtain ⟨X,Y,hh,hf⟩ := family (index_add hr) hs
  have he (t) : pFun D (arc X Y t) = m * L r * |wave (idx r) t| := by
    simp only [p_scale hs.pos,hf]
  have h0 : arc X Y 0 = X := by simp [arc]
  have hz : pFun D X = 0 := by simpa [h0,wave] using he 0
  have hp := mul_pos hs.pos (L_pos r)
  have ht : Tendsto (fun t => pFun D (arc X Y t)/t) (𝓝[>] 0) (𝓝 (m*L r)) := by
    simpa only [he,mul_one,mul_div_assoc] using (wave_limit (idx r)).const_mul (m*L r)
  refine ⟨mat X,⟨unit_mass hh.left,hz⟩,?_,?_⟩
  · rw [pack_mat]
    intro hd
    have hd' := hd.hasFDerivAt
    rw [(p_minimum hz).hasFDerivAt_eq_zero hd'] at hd'
    have h' : HasFDerivAt (pFun D) (0 : Space K r M →L[ℝ] ℝ) (arc X Y 0) := by rwa [h0]
    have hl := (h'.comp_hasDerivAt 0 (arc_diff X Y 0)).tendsto_slope_zero_right
    have hn : Tendsto (fun t => pFun D (arc X Y t)/t) (𝓝[>] 0) (𝓝 0) := by
      simpa [Function.comp_def,h0,hz,div_eq_inv_mul] using hl
    exact hp.ne' (tendsto_nhds_unique ht hn)
  · rw [localSlope,pack_mat]
    apply IsLeast.csInf_eq
    refine ⟨slope_upper hr hs hh.left hz,?_⟩
    rintro b ⟨_,δ,hδ,hb⟩
    apply le_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin,Icc_mem_nhdsGT (by linarith [pi_pos] : (0:ℝ) < π/2),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)] with t (ht : 0 < t) hi hl
    have ha := hh.exact (a:=0) ⟨le_rfl,by linarith [pi_pos]⟩ hi
    rw [h0,zero_sub,abs_neg,abs_of_pos ht] at ha
    have hi' := hb _ (hh.unit t) (ha.trans_lt hl)
    rw [hz,sub_zero,ha] at hi'
    exact (div_le_iff₀ ht).mpr ((le_abs_self _).trans hi')

theorem zero_maximum (hr : 0 < r) (hD : Dᵀ = -D) (hd : 2*r ≤ D.rank) :
    IsGreatest (localSlope D '' level D r 0) (scale D r*L r) := by
  have hs := scale_spec hD hr hd
  obtain ⟨F,hF,_,he⟩ := zero_sharp hr hs
  refine ⟨⟨F,hF,he⟩,?_⟩
  rintro _ ⟨B,hB,rfl⟩
  exact csInf_le ⟨0,fun _ h => h.1⟩ (slope_upper hr hs (level_norm hB) hB.2)
end
end FullPf
