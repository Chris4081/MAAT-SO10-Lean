import MAATSO10.SymmetryBase
/-! A bounded level and exact sign-flip averaging replace the centroid integral.
No linearity or distinguished fixed point is included in Symmetry. -/
noncomputable section
namespace MAAT.Heavy

variable {v a b l M g k : ℝ}

@[simp] lemma c0 : C 0 = 0 := by simpa using C_scale 0 (0 : Four)
@[simp] lemma p0 : P 0 = 0 := by simpa using P_scale 0 (0 : Four)
lemma e0 : energy v a b l M g k 0 = l*v^4 := by
  simp [energy,V,dot,← pow_mul]

lemma bounded_x (v b : ℝ) (ha : 0 < a) (hl : 0 < l) :
    ∃ B, ∀ x, V v a b l x ≤ l*v^4 → N x ≤ B := by
  have hc : Continuous (fun x => |b*v*C x|) :=
    (continuous_const.mul (poly_smooth DegreeLE.cube).continuous).abs
  obtain ⟨w,_,hw⟩ := (compact_sphere 1).exists_isMaxOn
    ⟨X₀ 1,show N (X₀ 1) = 1 by rw [(reference_data 1).1]; norm_num⟩ hc.continuousOn
  let B := |b*v*C w|
  refine ⟨(2*B/l)^2 + 4*v^2,?_⟩
  intro x hx
  by_contra! h
  have hn : 0 < N x := lt_of_le_of_lt (by positivity) h
  let t := Real.sqrt (N x)
  have ht : 0 < t := Real.sqrt_pos.mpr hn
  have ht2 : t^2 = N x := Real.sq_sqrt hn.le
  let y := t⁻¹ • x
  have hy : N y = 1 := by rw [N_scale,← ht2]; field_simp
  have he : x = t • y := by unfold y; rw [smul_inv_smul₀ ht.ne']
  have hb : -B ≤ b*v*C y := (neg_le_neg (show |b*v*C y| ≤ B from hw (show N y = 1 from hy))).trans (neg_abs_le _)
  have htB : 2*B/l < t := by nlinarith [sq_nonneg v]
  have hB := (div_lt_iff₀ hl).mp htB
  have hC : -(l*t^4/2) < b*v*C x := by
    conv_rhs => rw [he,C_scale]
    linarith only [mul_lt_mul_of_pos_right (show -(t*l)/2 < b*v*C y by linarith) (pow_pos ht 3)]
  have he' : 0 < l*t^2*(t^2-4*v^2) := mul_pos (by positivity)
    (by nlinarith [sq_nonneg (2*B/l)])
  unfold V at hx
  rw [← ht2] at hx
  linarith only [hx,he',hC,mul_nonneg ha.le ((quartic_bounds x).2.trans (quartic_bounds x).1),
    mul_nonneg hl.le (sq_nonneg (v^2))]

lemma radius_bound (v b g : ℝ) (ha : 0 < a) (hl : 0 < l) (hM : 0 < M) (hk : 0 ≤ k) :
    BddAbove (radius '' {z | energy v a b l M g k z = energy v a b l M g k 0}) := by
  obtain ⟨B,hB⟩ := bounded_x v b ha hl
  let d := Real.sqrt (24*B)
  let box : Set Four := Set.Icc (fun _ => -d) (fun _ => d)
  let H := fun x => 4*(l*v^4 - V v a b l x) + 2*g^2 * Z4 x
  have cont : Continuous H :=
    (continuous_const.mul (continuous_const.sub (poly_smooth (DegreeLE.potential v a b l)).continuous)).add
      (continuous_const.mul (poly_smooth degreeZ).continuous)
  have hb : (0 : Four) ∈ box :=
    ⟨fun _ => neg_nonpos.mpr (Real.sqrt_nonneg _), fun _ => Real.sqrt_nonneg _⟩
  obtain ⟨w,_,hw⟩ := (show IsCompact box from isCompact_Icc).exists_isMaxOn ⟨0,hb⟩ cont.continuousOn
  refine ⟨B + H w / M^2,?_⟩
  rintro _ ⟨⟨x,y⟩,hz,rfl⟩
  change energy v a b l M g k (x,y) = _ at hz
  rw [e0,energy] at hz
  dsimp only at hz
  have hx := hB x (by linarith [nn (M • y - g • U x),mul_nonneg hk (sq_nonneg (dot x y))])
  have hx' (i : Blade) : |x i| ≤ d := by
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]; linarith [coord_bound x i]
  have hc : H x ≤ H w := hw (show x ∈ box from
    ⟨fun i => (abs_le.mp (hx' i)).1,fun i => (abs_le.mp (hx' i)).2⟩)
  apply add_le_add hx
  apply (le_div_iff₀ (pow_pos hM 2)).mpr
  apply le_trans _ hc
  change N y * M^2 ≤ 4*(l*v^4 - V v a b l x) + 2*g^2 * Z4 x
  have he := nn (M • y - (2:ℝ) • (g • U x))
  simp only [n_sub,N_scale,U_sq,dot_right] at he hz
  linarith only [hz,he,mul_nonneg hk (sq_nonneg (dot x y))]

theorem origin (ha : 0 < a) (hl : 0 < l) (hM : 0 < M) (hk : 0 ≤ k)
    {f : Fields → Fields} (hf : Symmetry (energy v a b l M g k) f) : f 0 = 0 := by
  let F := energy v a b l M g k
  let S := radius '' {z | F z = F 0}
  have bd : BddAbove S := radius_bound v b g ha hl hM hk
  apply zero_radius
  have h : sSup S ≤ sSup S - radius (f 0) := by
    apply csSup_le (show S.Nonempty from ⟨_,0,rfl,rfl⟩)
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨w,he,hr,hw⟩ := flip_nonpos F (fun i z => (rot i z).2 _ _ _ _ _ _ _) z (f 0)
    obtain ⟨x,rfl⟩ := hf.1 w
    have hx : radius x ≤ sSup S := le_csSup bd ⟨x,(hf.2.2 x).symm.trans (he.trans hz),rfl⟩
    have hd := hf.2.1 x 0
    rw [prod_sub,sub_zero] at hd
    linarith only [hd,hw,hx,hr]
  have hn : 0 ≤ radius (f 0) := add_nonneg (nn _) (nn _)
  linarith
end MAAT.Heavy
