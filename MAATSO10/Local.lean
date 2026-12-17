import MAATSO10.Taylor
noncomputable section
namespace MAAT

theorem tube_remainder {v a b l m : ℝ} (hv : 0 < v) (hm : 0 < m) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x y t, Orbit v x → N y = 1 → 0 < t → t < ε →
      0 < m/2+t*cubicPart v a b l x y+t^2*leading a l y := by
  let G (z : (Four × Four) × ℝ) :=
    m/2 + z.2*cubicPart v a b l z.1.1 z.1.2 + z.2^2*leading a l z.1.2
  have hc : Continuous G := by
    have hh := (smoothV v a b l 1).continuous
    have hn := (smoothN 1).continuous
    have hp := (smoothP 1).continuous
    unfold G cubicPart leading
    fun_prop
  have h₀ : ({x | Orbit v x} ×ˢ {y | N y = 1}) ×ˢ ({0} : Set ℝ) ⊆ {z | 0 < G z} := by
    rintro ⟨⟨x,y⟩,t⟩ ⟨_,ht⟩
    change t = 0 at ht
    subst t
    simp [G,hm]
  obtain ⟨U,W,_,hw,hu,hw₀,he⟩ := generalized_tube_lemma
    ((compact_orbit hv).prod (compact_sphere 1)) isCompact_singleton
      (isOpen_lt continuous_const hc) h₀
  obtain ⟨ε,hε,hb⟩ := Metric.isOpen_iff.mp hw 0 (hw₀ (Set.mem_singleton _))
  refine ⟨ε,hε,?_⟩
  intro x y t hx hy ht hlt
  have hs : t ∈ W := hb (by simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos ht] using hlt)
  exact he (show ((x,y),t) ∈ U ×ˢ W from ⟨hu ⟨hx,hy⟩,hs⟩)

theorem local_of_normal {v a b l : ℝ} (h : Conditions v a b l)
    (normal : NormalBound v a b l) :
    LocalOrbit v a b l := by
  obtain ⟨m,hm,hl⟩ := normal
  obtain ⟨ε,hε,ht⟩ := tube_remainder (a := a) (b := b) (l := l) h.1 hm
  intro z hz
  have hc : Continuous (fun p => N (p-z)) := (smoothN 1).continuous.comp
    (continuous_id.sub continuous_const)
  have he : N (z-z) < ε^2 := by rw [sub_self,N_coords]; simp [sq_pos_of_pos hε]
  have hu := (isOpen_lt hc (continuous_const (y := ε^2))).eventually_mem
    (show z ∈ {p | N (p-z) < ε^2} from he)
  refine hu.mono fun p hp => ?_
  obtain ⟨x,hx⟩ := nearest_exists h.1 p
  by_cases eq : p = x
  · obtain ⟨hn,hc',hp'⟩ := on_orbit hx.1
    simp [eq,V,hn,hc',hp']
  let r := Real.sqrt (N (p-x))
  have hr : 0 < r := Real.sqrt_pos.mpr (N_pos (sub_ne_zero.mpr eq))
  have hlt : r < ε := (Real.sqrt_lt' hε).mpr (lt_of_le_of_lt (hx.2 z hz) hp)
  let y := r⁻¹ • (p-x)
  have hy : N y = 1 := by
    rw [N_scale,inv_pow,show r^2 = N (p-x) from Real.sq_sqrt (N_pos (sub_ne_zero.mpr eq)).le,
      inv_mul_cancel₀ (N_pos (sub_ne_zero.mpr eq)).ne']
  have hpx : line x y r = p := by
    unfold line y
    rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul,add_sub_cancel]
  have hm' := hl x y r hr (by rw [hpx]; exact hx) hy
  rw [← hpx,orbit_expansion h hx.1]
  apply mul_nonneg (sq_nonneg _)
  linarith only [hm',ht x y r hx.1 hy hr hlt]
end MAAT
