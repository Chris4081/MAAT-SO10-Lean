import MAATSO10.Plane
noncomputable section
namespace MAAT

lemma first_in (a : Axis) : a ∈ first.val ↔ inside a := by
  fin_cases a <;> decide

lemma missing_axis {a b c : Axis} (ha : inside a) (hb : inside b) (hc : inside c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ j, inside j ∧ a ≠ j ∧ b ≠ j ∧ c ≠ j ∧ ({a,b,c,j} : Finset Axis) = first.val := by
  have sub : ({a,b,c} : Finset Axis) ⊆ first.val := by
    intro i hi
    rw [first_in]
    simp at hi
    rcases hi with rfl|rfl|rfl <;> assumption
  have size : ({a,b,c} : Finset Axis).card = 3 := by simp [hab,hac,hbc]
  have neq : ¬ first.val ⊆ ({a,b,c} : Finset Axis) := by
    intro hh
    have le := Finset.card_le_card hh
    rw [size,first.property] at le; omega
  obtain ⟨j,hj,hj'⟩ := Finset.not_subset.mp neq
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hj'
  refine ⟨j,(first_in j).mp hj,Ne.symm hj'.1,Ne.symm hj'.2.1,Ne.symm hj'.2.2,?_⟩
  apply Finset.eq_of_subset_of_card_le
  · intro i hi
    simp at hi
    rw [first_in]
    rcases hi with rfl|rfl|rfl|rfl <;> first | assumption | exact (first_in _).mp hj
  · rw [first.property]
    simp [hab,hac,hbc,Ne.symm hj'.1,Ne.symm hj'.2.1,Ne.symm hj'.2.2]

theorem tangent_zero {v : ℝ} (hv : 0 < v) {p : Four} (h : Nearest v p (X₀ v))
    {a b c k : Axis} (ha : inside a) (hb : inside b) (hc : inside c) (hk : ¬ inside k) :
    e p a b c k = 0 := by
  by_cases hab : a=b
  · subst b; linarith only [flip₁ p a a c k]
  by_cases hac : a=c
  · subst c; linarith only [flip₁ p a b a k,flip₂ p b a a k]
  by_cases hbc : b=c
  · subst c; linarith only [flip₂ p a b b k]
  obtain ⟨j,hj,haj,hbj,hcj,hs⟩ := missing_axis ha hb hc hab hac hbc
  have ne {i : Axis} (hi : inside i) : i ≠ k := fun he => hk (he ▸ hi)
  let σ : ℝ := sgn4 a b c j
  have sz : ({a,b,c,j} : Finset Axis).card = 4 := (congrArg Finset.card hs).trans first.property
  have sq : σ^2 = 1 := by unfold σ; exact_mod_cast sign_unit a b c j sz
  have eval (X : Four) : e X a b c j = σ * X first := by
    simp only [e,pick,dif_pos sz,show (⟨{a,b,c,j},sz⟩ : Blade) = first from Subtype.ext hs,σ]
  let f (t : ℝ) := Real.cos t * p first + Real.sin t * (σ * e p a b c k)
  have he (t : ℝ) : f t = changeAxes (plane j k t) p first := by
    have hh := plane_apply haj (ne ha) hbj (ne hb) hcj (ne hc) p t
    rw [eval,eval] at hh
    unfold f
    linear_combination -σ * hh + (changeAxes (plane j k t) p first - Real.cos t*p first)*sq
  have hl : IsLocalMax f 0 := by
    apply IsMaxOn.isLocalMax (s := Set.univ) _ Filter.univ_mem
    intro t _
    change f t ≤ f 0
    rw [he t,show f 0 = p first by simp [f]]
    exact first_max hv h (plane_orth _ _ (ne hj) _)
  have hd : HasDerivAt f (σ*e p a b c k) 0 := by
    simpa [f] using (((Real.hasDerivAt_cos 0).mul_const (p first)).add
      ((Real.hasDerivAt_sin 0).mul_const (σ*e p a b c k)))
  exact (mul_eq_zero.mp (hl.hasDerivAt_eq_zero hd)).resolve_left
    (by intro hz; rw [hz] at sq; norm_num at sq)

theorem angular_projection {v t : ℝ} {Y : Four} (hv : 0 < v) (ht : 0 < t)
    (h : Nearest v (line (X₀ v) Y t) (X₀ v)) :
    AngularOnly (Y-Y first • unitBlade) := by
  have hz : (Y-Y first • unitBlade) first = 0 := by simp [unit_single]
  intro a b c k ha hb hc
  by_cases hk : inside k
  · exact op_zero_core hz (i := (a,b)) (j := (c,k)) ⟨ha,hb⟩ ⟨hc,hk⟩
  have hu : e unitBlade a b c k = 0 := by
    have hn : ¬core (c,k) := fun hh => hk hh.2
    exact (op_sym unitBlade (a,b) (c,k)).trans (A0_support _ _ hn)
  have he := tangent_zero hv h ha hb hc hk
  change op (line (X₀ v) Y t) (a,b) (c,k) = 0 at he
  change op (Y-Y first • unitBlade) (a,b) (c,k) = 0
  have he' : op unitBlade (a,b) (c,k) = 0 := hu
  rw [line,X₀,op_add,op_scale,op_scale] at he
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,he',mul_zero,zero_add] at he
  rw [sub_eq_add_neg,← neg_one_smul ℝ (Y first • unitBlade),op_add,op_scale,op_scale]
  simp [he',(mul_eq_zero.mp he).resolve_left ht.ne']

end MAAT
