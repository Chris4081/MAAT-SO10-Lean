import ProbeJoint

noncomputable section
namespace PairProbe
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single Rest BasisF Finset LinearF Audit FrameBudget
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6500000
set_option maxRecDepth 4500

theorem discriminant (a b c : ℝ) (hc : 0 ≤ c)
    (test : ∀ t : ℝ, 0 ≤ a + 2*t*b + t^2*c) : b^2 ≤ a*c := by
  rcases hc.eq_or_lt with z|p
  · subst c
    by_cases h : b = 0
    · simp [h]
    have f := test (-(a+1)/(2*b))
    rw [mul_zero,add_zero,show 2*(-(a+1)/(2*b))*b = -(a+1) by field_simp] at f
    linarith
  have f := test (-b/c)
  field_simp at f
  linarith

variable {ι κ : Type} [Fintype ι] [Fintype κ]
def CrossOK (x : Input) (k : ℝ) (Z : ι → Input) (Y : κ → Input) : Prop :=
  ∀ u v, InTest Z u → InTest Y v →
    (Kform x k u v)^2 ≤ Kform x k u u * Kform x k v v

theorem k_sign (x : Input) (k : ℝ) (Z : ι → Input) :
    (compressK x k Z).PosSemidef ↔ ∀ u, InTest Z u → 0 ≤ Kform x k u u := by
  simp_rw [matrix_iff_test,k_diag,neg_nonneg]

omit [Fintype ι] [Fintype κ] in
theorem span_union (Z : ι → Input) (Y : κ → Input) (w : Input) :
    InTest (Sum.elim Z Y) w ↔ ∃ u v, InTest Z u ∧ InTest Y v ∧ u+v=w := by
  have e : Set.range (Sum.elim Z Y) = Set.range Z ∪ Set.range Y := by
    ext y
    constructor
    · rintro ⟨i,rfl⟩
      cases i with
      | inl a => exact Or.inl ⟨a,rfl⟩
      | inr b => exact Or.inr ⟨b,rfl⟩
    rintro (⟨a,rfl⟩|⟨b,rfl⟩)
    · exact ⟨Sum.inl a,rfl⟩
    exact ⟨Sum.inr b,rfl⟩
  unfold InTest
  rw [e,Submodule.span_union,Submodule.mem_sup]
  constructor
  · rintro ⟨u,h,v,g,p⟩
    exact ⟨u,v,h,g,p⟩
  rintro ⟨u,v,h,g,p⟩
  exact ⟨u,h,v,g,p⟩

theorem glue (x : Input) (k : ℝ) (Z : ι → Input) (Y : κ → Input) :
    (compressK x k (Sum.elim Z Y)).PosSemidef ↔
      (compressK x k Z).PosSemidef ∧ (compressK x k Y).PosSemidef ∧ CrossOK x k Z Y := by
  rw [k_sign,k_sign,k_sign]
  constructor
  · intro h
    have hu (u) (p : InTest Z u) := h u ((span_union Z Y u).mpr
      ⟨u,0,p,Submodule.zero_mem _,add_zero _⟩)
    have hv (v) (p : InTest Y v) := h v ((span_union Z Y v).mpr
      ⟨0,v,Submodule.zero_mem _,p,zero_add _⟩)
    refine ⟨hu,hv,?_⟩
    intro u v a b
    apply discriminant _ _ _ (hv v b)
    intro t
    have d := h _ ((span_union Z Y (u+t • v)).mpr ⟨u,t • v,a,Submodule.smul_mem _ t b,rfl⟩)
    simp only [map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
      smul_eq_mul,k_symm x k v u] at d
    linarith only [d]
  rintro ⟨h,g,j⟩ w e
  obtain ⟨u,v,a,b,rfl⟩ := (span_union Z Y w).mp e
  simp only [map_add,ContinuousLinearMap.add_apply,k_symm x k v u]
  have z := j u v a b
  have d : 0 ≤ Kform x k u u + Kform x k v v := add_nonneg (h u a) (g v b)
  by_contra! r
  have y : Kform x k u u + Kform x k v v < -2 * Kform x k u v := by linarith only [r]
  have m := pow_lt_pow_left₀ y d (by decide : 2 ≠ 0)
  nlinarith only [m,z,sq_nonneg (Kform x k u u - Kform x k v v)]

theorem crossing (x : Input) (k : ℝ) (Z : ι → Input) (Y : κ → Input)
    (u v : Input) (hu : InTest Z u) (hv : InTest Y v)
    (d1 : Kform x k u u < 7.192) (d2 : Kform x k v v < 7.192)
    (b : Kform x k u v < -10.382) :
    Kform x k (u+v) (u+v) < -6.38 ∧ ¬ (compressK x k (Sum.elim Z Y)).PosSemidef := by
  have neg : Kform x k (u+v) (u+v) < -6.38 := by
    simp only [map_add,ContinuousLinearMap.add_apply,k_symm x k v u]
    linarith only [d1,d2,b]
  refine ⟨neg,fun h => ?_⟩
  have ok := (k_sign _ _ _).mp h _ ((span_union Z Y (u+v)).mpr ⟨u,v,hu,hv,rfl⟩)
  linarith only [ok,neg]

end PairProbe
#check PairProbe.discriminant
#print axioms PairProbe.discriminant
#check PairProbe.k_sign
#print axioms PairProbe.k_sign
#check PairProbe.span_union
#print axioms PairProbe.span_union
#check PairProbe.glue
#print axioms PairProbe.glue
#check PairProbe.crossing
#print axioms PairProbe.crossing
