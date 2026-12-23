import ProjectionCompatibility.Exact
namespace FullPf
open Matrix Real Set PCT.Profil Filter Topology
noncomputable section
variable {K M : Type*} [RCLike K] [Fintype M] {r k : ℕ}
    {X : Space K r M} {D : Matrix M M K} {m q : ℝ}

theorem low_rank (hD : Dᵀ = -D) (hd : D.rank < 2*r) :
    scale D r = 0 ∧ (∀ F : Matrix (Rows r) M K, p D F = 0) ∧
    ∀ x : Space K r M, HasFDerivAt (pFun D) (0 : Space K r M →L[ℝ] ℝ) x := by
  have he (F : Matrix (Rows r) M K) : p D F = 0 := by rw [p_factor,rank_zero hD F hd,norm_zero,mul_zero]
  have hh : pFun (r:=r) D = fun _ => 0 := funext (fun x => he (mat x))
  exact ⟨scale_zero hd,he,fun x => by rw [hh];exact hasFDerivAt_const _ _⟩

theorem zero_matrix (hr : 0 < r) (F : Matrix (Rows r) M K) : p 0 F = 0 :=
  (low_rank (D:=(0 : Matrix M M K)) (r:=r) (by simp) (by rw [Matrix.rank_zero];omega)).2.1 F

lemma tip_eq (hr : 0 < r) (hm : 0 < m) : u r m (m*P r) = tip (idx r) := by
  have hh := root_physical hr hm (show m*P r ∈ Icc 0 (m*P r) from
    ⟨(mul_pos hm (P_pos hr)).le,le_rfl⟩)
  symm
  apply (hh.2 _ ⟨(tip_bounds _).1.le,le_rfl⟩).mp
  rw [← cap_ratio hr hm,div_pow,← mul_pow]
  exact (mul_div_cancel₀ _ (pow_ne_zero 2 (mul_pos hm (L_pos r)).ne')).symm

theorem top_gradient (hr : 0 < r) (hs : Selected D r m)
    {F : Matrix (Rows r) M K} (hF : F ∈ level D r (m*P r)) : gradSq D F = 0 := by
  have hu := (maximum_selected hr hs (show m*P r ∈ Ioc 0 (m*P r) from
    ⟨mul_pos hs.pos (P_pos hr),le_rfl⟩)).2 (show gradSq D F ∈ _ from ⟨F,hF,rfl⟩)
  have he : G r m (m*P r) = 0 := by
    rw [G,tip_eq hr hs.pos,rate,tip,mul_one_div_cancel (by positivity)]
    simp
  rw [he] at hu
  exact le_antisymm hu (sq_nonneg _)

theorem two_rows (hm : 0 < m) (hq : q ∈ Icc 0 (m*P 1)) :
    G 1 m q = 4*(m^2-q^2) := by
  have hh := root_physical (by decide : 0 < 1) hm hq
  have he := (hh.2 _ hh.1).mpr rfl
  have hl : L 1 = 2 := by norm_num [L,base,idx]
  rw [G,hl,rate,show idx 1 = 0 from rfl]
  rw [hl,psi,show idx 1 = 0 from rfl] at he
  norm_num at he ⊢
  linarith only [he]

lemma branch_zero (k : ℕ) : branch k 0 = 0 := by
  have h : (0:ℝ) ∈ Icc 0 (psi k (tip k)) := by
    have := (tip_bounds k)
    rw [psi];exact ⟨le_rfl,mul_nonneg this.1.le (pow_nonneg (by linarith [this.2]) _)⟩
  exact (psi_mono k).injOn (branch_mem k _) ⟨le_rfl,(tip_bounds k).1.le⟩
    ((branch_valid h).2.trans (by simp [psi]))

lemma time_zero (k : ℕ) : timeAt k 0 = 0 := by simp [timeAt,coord,branch_zero]

theorem limit_profile (hr : 0 < r) (hD : Dᵀ = -D) (hd : 2*r ≤ D.rank) :
    Tendsto (maximum D r) (𝓝[>] 0) (𝓝 ((scale D r*L r)^2)) := by
  let m := scale D r
  have hm : 0 < m := (scale_spec hD hr hd).pos
  have hh : ∀ᶠ q in 𝓝[>] (0:ℝ), q ∈ Ioc 0 (m*P r) :=
    Ioc_mem_nhdsGT (mul_pos hm (P_pos hr))
  have he : ∀ᶠ q in 𝓝[>] (0:ℝ), maximum D r q = G r m q :=
    hh.mono fun _ h => (exact_profile hr hD hd h).csSup_eq
  apply Tendsto.congr' (f₁:=G r m) (he.mono fun _ h => h.symm)
  have ht : Tendsto (fun q => (q/(m*L r))^2) (𝓝[>] 0)
      (𝓝[Icc 0 (psi (idx r) (tip (idx r)))] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (continuousAt_id.tendsto (x:=(0:ℝ)) |>.mono_left nhdsWithin_le_nhds
        |>.div_const (m*L r) |>.pow 2)
    · exact hh.mono fun _ h => ⟨sq_nonneg _,((valid_iff hr hm).mpr ⟨h.1.le,h.2⟩).2⟩
  have h0 := ((valid_iff hr hm).mpr (show (0:ℝ) ∈ Icc 0 (m*P r) from
    ⟨le_rfl,(mul_pos hm (P_pos hr)).le⟩)).2
  simp only [zero_div,zero_pow (by decide : 2 ≠ 0)] at h0
  have hu : Tendsto (u r m) (𝓝[>] 0) (𝓝 0) := by
    have h := (branch_cont (idx r) 0 ⟨le_rfl,h0⟩).tendsto.comp ht
    rw [branch_zero] at h;exact h
  have hc : Continuous (rate (idx r)) := by unfold rate;fun_prop
  have h := (hc.continuousAt.tendsto.comp hu).const_mul ((m*L r)^2)
  rw [show rate (idx r) 0 = 1 by simp [rate],mul_one] at h
  exact h
end
end FullPf
