import ProjectionCompatibility.Physical
namespace FullPf
open Matrix Real Set PCT.Profil
noncomputable section
variable {K M : Type*} [RCLike K] [Fintype M] {r : ℕ}
    {X Y : Space K r M} {D : Matrix M M K} {m q q' : ℝ} {F : Matrix (Rows r) M K}

def level (D : Matrix M M K) (r : ℕ) (q : ℝ) :=
  {F : Matrix (Rows r) M K | mass F = 1 ∧ p D F = q}
def distances (D : Matrix M M K) (r : ℕ) (q q' : ℝ) :=
  {d | ∃ F ∈ level D r q, ∃ H ∈ level D r q', angle (pack F) (pack H) = d}

lemma level_norm (h : F ∈ level D r q) : ‖pack F‖ = 1 :=
  unit_sq ((frob (pack F)).trans h.1)
lemma level_f (hm : 0 < m) (h : F ∈ level D r q) :
    f (idx r) D m (pack F) = q/(m*L r) := by
  rw [normalized hm,pFun,mat_pack,h.2]
lemma to_level (hm : 0 < m) (hx : ‖X‖ = 1) (he : f (idx r) D m X = q/(m*L r)) :
    mat X ∈ level D r q := by
  rw [normalized hm] at he
  exact ⟨unit_mass hx,(div_left_inj' (mul_pos hm (L_pos r)).ne').mp he⟩

theorem range_selected (hr : 0 < r) (hs : Selected D r m) :
    (level D r q).Nonempty ↔ q ∈ Icc 0 (m * P r) := by
  rw [← valid_iff hr hs.pos]
  constructor
  · rintro ⟨F,hF⟩
    rw [← level_f hs.pos hF]
    exact ⟨f_nonneg _ _ hs.pos _,f_bound (index_add hr) hs (level_norm hF)⟩
  · intro hv
    obtain ⟨X,Y,hh,hf⟩ := family (index_add hr) hs
    obtain ⟨hx,he⟩ := realize hh hf hv
    exact ⟨_,to_level hs.pos hx he⟩

theorem unique_product (hr : 0 < r) (hs : Selected D r m) {b : ℝ} (hb : Selected D r b) :
    m = b := by
  have h (c d : ℝ) (hc : Selected D r c) (hd : Selected D r d) : c ≤ d :=
    (mul_le_mul_iff_left₀ (P_pos hr)).mp
      (((range_selected hr hd).mp ((range_selected hr hc).mpr
        ⟨(mul_pos hc.pos (P_pos hr)).le,le_rfl⟩)).2)
  exact le_antisymm (h _ _ hs hb) (h _ _ hb hs)

theorem maximum_selected (hr : 0 < r) (hs : Selected D r m) (hq : q ∈ Ioc 0 (m*P r)) :
    IsGreatest (gradSq D '' level D r q) (G r m q) := by
  have hv := (valid_iff hr hs.pos).mpr (show q ∈ Icc 0 (m*P r) from ⟨hq.1.le,hq.2⟩)
  have hp := div_pos hq.1 (mul_pos hs.pos (L_pos r))
  constructor
  · obtain ⟨X,Y,hh,hf⟩ := family (index_add hr) hs
    obtain ⟨hx,he⟩ := realize hh hf hv
    have hl := to_level hs.pos hx he
    refine ⟨_,hl,?_⟩
    rw [grad_rescale hs.pos (show 0 < pFun D _ from hq.1.trans_eq hl.2.symm),
      realize_grad (index_add hr) hs hh hf hv hp];rfl
  · rintro _ ⟨B,hB,rfl⟩
    have he := level_f hs.pos hB
    have hb := sphere_upper (index_add hr) hs (level_norm hB) (hp.trans_eq he.symm)
    rw [he] at hb
    have hh := grad_rescale (X:=pack B) hs.pos (D:=D) (hq.1.trans_eq hB.2.symm)
    rw [mat_pack] at hh
    rw [hh]
    exact mul_le_mul_of_nonneg_left hb (sq_nonneg _)

theorem distance_selected (hr : 0 < r) (hs : Selected D r m)
    (hq : q ∈ Icc 0 (m*P r)) (hq' : q' ∈ Icc 0 (m*P r)) :
    IsLeast (distances D r q q') |T r m q - T r m q'| := by
  constructor
  · obtain ⟨X,Y,hh,hf⟩ := family (index_add hr) hs
    have hv := (valid_iff hr hs.pos).mpr hq
    have hv' := (valid_iff hr hs.pos).mpr hq'
    obtain ⟨hx,he⟩ := realize hh hf hv
    obtain ⟨hy,he'⟩ := realize hh hf hv'
    exact ⟨_,to_level hs.pos hx he,_,to_level hs.pos hy he',
      hh.exact (wave_at hv).1 (wave_at hv').1⟩
  · rintro _ ⟨B,hB,C,hC,rfl⟩
    have hb := distance_lower (index_add hr) hs (level_norm hB) (level_norm hC)
    rw [level_f hs.pos hB,level_f hs.pos hC] at hb
    exact hb
end
end FullPf
