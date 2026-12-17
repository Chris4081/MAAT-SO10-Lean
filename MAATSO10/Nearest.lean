import MAATSO10.Count
noncomputable section
namespace MAAT
open scoped Matrix

theorem N_pos {x : Four} (h : x ≠ 0) : 0 < N x := by
  rw [N_coords]
  have hn : 0 ≤ ∑ i, (x i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine hn.lt_of_ne ?_
  intro he
  apply h
  funext i
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => sq_nonneg _)).mp he.symm i (Finset.mem_univ _))

theorem compact_sphere (s : ℝ) : IsCompact {x | N x = s} := by
  let R := Real.sqrt (24*s)
  apply (isCompact_Icc (a := fun _ : Blade => -R) (b := fun _ => R)).of_isClosed_subset
    (isClosed_eq (smoothN 1).continuous continuous_const)
  intro x hx
  have bound : ∀ i, |x i| ≤ R := by
    intro i
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs,← show N x = s from hx]
    exact coord_bound _ _
  exact ⟨fun i => (abs_le.mp (bound i)).1,fun i => (abs_le.mp (bound i)).2⟩

theorem orbit_iff {v : ℝ} (hv : 0 < v) (x : Four) :
    Orbit v x ↔ N x = v^2 ∧ D x = 0 := by
  constructor
  · intro h
    refine ⟨(on_orbit h).1,?_⟩
    obtain ⟨g,m⟩ := h
    have e : x = changeAxes gᵀ (X₀ v) := by
      apply op_injective
      rw [m.2.2,change_op,lift_trans,Matrix.transpose_transpose]
    rw [e,oD _ (by rw [Matrix.transpose_transpose]; exact m.1),X₀,quart_D.smul,unit_DZ.1,mul_zero]
  · exact fun h => zero_defect hv _ h.1 h.2

theorem compact_orbit {v : ℝ} (hv : 0 < v) : IsCompact {x | Orbit v x} := by
  simp_rw [orbit_iff hv]
  have hd : Continuous D := (poly_smooth degreeD).continuous
  exact (compact_sphere (v^2)).inter_right (isClosed_eq hd continuous_const)

def Nearest (v : ℝ) (p x : Four) := Orbit v x ∧ ∀ z, Orbit v z → N (p-x) ≤ N (p-z)

theorem nearest_exists {v : ℝ} (hv : 0 < v) (p : Four) : ∃ x, Nearest v p x := by
  have hc : Continuous (fun x => N (p-x)) :=
    (smoothN 1).continuous.comp (continuous_const.sub continuous_id)
  obtain ⟨x,hx,hm⟩ := (compact_orbit hv).exists_isMinOn ⟨_,reference_mem v⟩ hc.continuousOn
  exact ⟨x,hx,fun _ hz => hm hz⟩

def NormalBound (v a b l : ℝ) :=
  ∃ m : ℝ, 0 < m ∧ ∀ x y t, 0 < t → Nearest v (line x y t) x → N y = 1 →
    m ≤ Hess (V v a b l) x (fun _ => y)

end MAAT
