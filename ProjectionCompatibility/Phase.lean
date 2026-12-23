import ProjectionCompatibility.Circle
namespace FullPf
open Matrix Real Set PCT.Profil
noncomputable section
variable {K M : Type*} [RCLike K] [Fintype M] {r k : ℕ}
    {X Y : Space K r M} {D : Matrix M M K} {m : ℝ}

theorem phase_exists (a : K) : ∃ c : K, ‖c‖ = 1 ∧ c*a = (‖a‖:K) := by
  by_cases ha : a = 0
  · exact ⟨1,norm_one,by simp [ha]⟩
  have hn := norm_pos_iff.mpr ha
  have hh : (‖a‖:K) ≠ 0 := by exact_mod_cast hn.ne'
  refine ⟨star a / (‖a‖:K),?_,?_⟩
  · simp [norm_div,div_self hn.ne']
  · rw [div_mul_eq_mul_div,RCLike.star_def,RCLike.conj_mul];field_simp

lemma phase_f (k : ℕ) (D : Matrix M M K) (m : ℝ) (Y : Space K r M) {c : K} (hc : ‖c‖ = 1) :
    f k D m (c • Y) = f k D m Y := by
  have he : mat (c • Y) = (c • (1 : Matrix (Rows r) (Rows r) K)) * mat Y := by
    rw [Matrix.smul_mul,Matrix.one_mul];rfl
  unfold f amp val
  rw [he,g_left,det_smul,norm_mul,norm_mul,norm_pow,hc,det_one,norm_one,one_pow,one_mul,one_mul]

lemma join_arc (hx : ‖X‖ = 1) (hy : ‖Y‖ = 1) {t : ℝ} (ht : t ∈ Icc 0 (π/2))
    (hi : inner K X Y = (cos t:K)) :
    (t = 0 ∧ Y = X) ∨ ∃ Z, Pair X Z ∧ arc X Z t = Y := by
  have hh : inner ℝ X Y = cos t := by rw [ip_real,hi,RCLike.ofReal_re]
  have he : ‖Y - cos t • X‖^2 = sin t ^ 2 := by
    rw [norm_sub_sq_real,real_inner_smul_right,real_inner_comm,hh,norm_smul,hy,hx,
      Real.norm_eq_abs,mul_one,sq_abs]
    linarith [sin_sq_add_cos_sq t]
  rcases ht.1.eq_or_lt with h|h
  · left; subst t; simp at he; exact ⟨rfl,sub_eq_zero.mp he⟩
  right
  have hs := sin_pos_of_pos_of_lt_pi h (by linarith [ht.2,pi_pos])
  refine ⟨(sin t)⁻¹ • (Y - cos t • X),⟨hx,?_,?_⟩,?_⟩
  · apply unit_sq
    rw [norm_smul,mul_pow,he,Real.norm_eq_abs,sq_abs];field_simp
  · rw [RCLike.real_smul_eq_coe_smul (K:=K),inner_smul_right,inner_sub_right,
      RCLike.real_smul_eq_coe_smul (K:=K),inner_smul_right,hi,inner_self_eq_norm_sq_to_K,hx]
    simp
  · rw [arc,smul_inv_smul₀ hs.ne',add_sub_cancel]

theorem distance_lower (hk : k+2 = 2*r) (hs : Selected D r m)
    (hx : ‖X‖ = 1) (hy : ‖Y‖ = 1) :
    |timeAt k (f k D m X) - timeAt k (f k D m Y)| ≤ angle X Y := by
  obtain ⟨c,hc,he⟩ := phase_exists (inner K X Y)
  have hc' : ‖c • Y‖ = 1 := by rw [norm_smul,hc,hy,one_mul]
  have ht : angle X Y ∈ Icc 0 (π/2) :=
    ⟨arccos_nonneg _,arccos_le_pi_div_two.mpr (norm_nonneg _)⟩
  have hb : ‖inner K X Y‖ ≤ 1 := by simpa [hx,hy] using norm_inner_le_norm (𝕜:=K) X Y
  have hi : inner K X (c • Y) = (cos (angle X Y):K) := by
    rw [inner_smul_right,he,angle,cos_arccos (by linarith [norm_nonneg (inner K X Y)]) hb]
  rw [← phase_f k D m Y hc,abs_sub_comm]
  rcases join_arc hx hc' ht hi with ⟨_,h⟩|⟨Z,hz,he'⟩
  · rw [h,sub_self,abs_zero];exact ht.1
  · rw [← he']; exact arc_bound hk hs hz ht.1
end
end FullPf
