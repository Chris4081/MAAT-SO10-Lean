import MAATSO10.Rows
noncomputable section
namespace MAAT

theorem lower_degree {v a b l : ℝ} (h : Conditions v a b l)
    (span : ReflectionSpan)
    {F : Four → ℝ} (inv : Invariant F) (hm : GlobalAt F (X₀ v))
    (he : Hess F (X₀ v) = Hess (V v a b l) (X₀ v)) : ¬ DegreeLE 5 F := by
  intro h₅
  have h₄ := drop_fifth h₅ hm
  let G := fun x => F x - V v a b l x
  have hg : Invariant G := by
    intro g x y m
    unfold G
    rw [inv _ _ _ m,invariantV v a b l _ _ _ m]
  obtain ⟨c,r,q,d,p,z,w,hg'⟩ := span G (h₄.sub (DegreeLE.potential _ _ _ _)) hg
  have e : ∀ x, mirror x = x →
      F x - V v a b l x = c+r*N x+q*N x^2+angular d p z w x := by
    intro x hx
    have hh := hg' x
    unfold average expansion G at hh
    rw [hx] at hh
    linarith
  have hf := poly_smooth h₄
  have hr := radial_test hf h.1 hm he (c := c) (p := r) (q := q) (by
    intro t; rw [e _ (fixed_reference _),(reference_data t).1,angular_zero]; ring)
  obtain ⟨rfl,rfl⟩ := hr
  have hlin : ∀ x, mirror x = x → F x - V v a b l x = c+angular d p z w x := by
    intro x hx; simpa using e x hx
  have hh : ∀ y, mirror y = y → row v (angular d p z w) y = 0 := by
    intro y hy
    have hh := same_curv hf (by simpa using smoothV v a b l 2) he y
    have heq : (fun t => F (line (X₀ v) y t)-V v a b l (line (X₀ v) y t)) =
        fun t => c+angular d p z w (line (X₀ v) y t) :=
      funext fun t => hlin _ (fixed_line (fixed_reference v) hy t)
    rw [heq,iteratedDeriv_const_add (by decide : 0 < 2)] at hh
    exact hh
  obtain ⟨rfl,rfl,rfl,rfl⟩ := probe_injective h.1 (probe_table v) d p z w hh
  have e₀ := hlin _ (fixed_reference v)
  have ec := hlin _ (fixed_witness v b)
  simp only [angular, zero_mul,add_zero] at e₀ ec
  linarith only [e₀,ec,hm (XC v b),cayley_counterexample h]

end MAAT
