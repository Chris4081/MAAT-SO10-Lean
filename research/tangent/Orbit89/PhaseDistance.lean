import Orbit89.Reference

/- Replace an arbitrary complex multiple of the reference field by a
   genuine orbital rotation, even when the overlap is zero. -/
noncomputable section
namespace Orbit89
open Paper16 Purity16 Orbit16
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 4200000

theorem best_phase (t : ℂ) : ∃ a : ℂ, ‖a‖ = 1 ∧ a*t = (‖t‖ : ℂ) := by
  by_cases h : t = 0
  · exact ⟨1,norm_one,by simp [h]⟩
  have p := norm_pos_iff.mpr h
  have hn : (‖t‖ : ℂ) ≠ 0 := by exact_mod_cast p.ne'
  refine ⟨conj t / (‖t‖ : ℂ),?_,?_⟩
  · rw [norm_div,RCLike.norm_conj,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos p,div_self p.ne']
  · rw [div_mul_eq_mul_div,Complex.conj_mul',pow_two,mul_div_cancel_right₀ _ hn]

theorem phase_cost (u v : Space) (hu : ‖u‖^2 = 1) (hv : ‖v‖^2 = 1) (c : ℂ) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ ‖a • u - v‖^2 ≤ 2*‖u - c • v‖^2 := by
  let t := ⟪v,u⟫_ℂ
  have l : ‖t‖^2 ≤ ‖t‖ := by
    have q := pow_le_pow_left₀ (norm_nonneg t)
      (show ‖t‖ ≤ ‖v‖*‖u‖ from norm_inner_le_norm _ _) 2
    rw [mul_pow,hv,hu,one_mul] at q
    nlinarith only [q,norm_nonneg t]
  have h : RCLike.re ⟪u,c • v⟫_ℂ ≤ ‖c‖*‖t‖ := by
    apply le_trans (Complex.re_le_norm _)
    rw [inner_smul_right,norm_mul,← inner_conj_symm u v,RCLike.norm_conj]
  obtain ⟨a,ha,e⟩ := best_phase t
  refine ⟨a,ha,?_⟩
  have f : RCLike.re ⟪v,a • u⟫_ℂ = ‖t‖ := by
    rw [inner_smul_right]
    change RCLike.re (a*t) = _
    rw [e]
    exact Complex.ofReal_re _
  rw [norm_sub_rev (a • u),norm_sub_sq (𝕜:=ℂ),f,norm_sub_sq (𝕜:=ℂ),
    norm_smul,norm_smul,mul_pow,mul_pow,hu,hv,ha]
  linarith only [l,h,sq_nonneg (‖c‖-‖t‖)]

theorem move_phase (x : Input) (a : ℂ) (ha : ‖a‖ = 1) :
    ∃ U : Matrix10, Unitary16.Unitary U ∧ Cut16.move U x = a • x := by
  apply scalar_phase x (a • x) (conj a) ((RCLike.norm_conj a).trans ha)
  rw [load_smul,smul_smul,Complex.conj_mul',ha,Complex.ofReal_one,one_pow,one_smul]

theorem coord_difference (x y : Input) :
    (∑ i, ‖x i - y i‖^2) = ‖load x - load y‖^2 := by
  have h : load (x - y) = load x - load y := by
    ext s : 1
    by_cases hs : s.card = 4
    · rw [PiLp.sub_apply,load_at _ ⟨s,hs⟩,load_at _ ⟨s,hs⟩,load_at _ ⟨s,hs⟩];rfl
    · rw [PiLp.sub_apply,load_grade _ _ hs,load_grade _ _ hs,load_grade _ _ hs,sub_zero]
  rw [← h,load_norm];rfl

theorem phase_distance (x : Input) (unit : ∑ i, ‖x i‖^2 = 1) (c : ℂ) :
    ∃ U : Matrix10, Unitary16.Unitary U ∧
      (∑ i, ‖Cut16.move U x i - starState i‖^2) ≤ 2*‖load x - c • load starState‖^2 := by
  obtain ⟨a,ha,h⟩ := phase_cost (load x) (load starState) ((load_norm x).trans unit)
    ((load_norm starState).trans star_data.1.1) c
  obtain ⟨U,hu,r⟩ := move_phase x a ha
  refine ⟨U,hu,?_⟩
  rw [coord_difference,r,load_smul]
  exact h

end Orbit89
#check Orbit89.best_phase
#print axioms Orbit89.best_phase
#check Orbit89.phase_cost
#print axioms Orbit89.phase_cost
#check Orbit89.move_phase
#print axioms Orbit89.move_phase
#check Orbit89.coord_difference
#print axioms Orbit89.coord_difference
#check Orbit89.phase_distance
#print axioms Orbit89.phase_distance
