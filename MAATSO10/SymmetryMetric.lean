import MAATSO10.SymmetryFamily
import Mathlib.Analysis.Calculus.Deriv.MeanValue
/-! Passage from the kinetic metric on tangent vectors to global distances. -/
noncomputable section
namespace MAAT.Heavy

def testLinear (d : Fields) : Fields →ₗ[ℝ] ℝ where
  toFun := fun z => product z d
  map_add' := by
    intro x y
    simp only [product,Prod.fst_add,Prod.snd_add,dot_add]
    ring
  map_smul' := by
    intro t x
    simp only [product,Prod.smul_fst,Prod.smul_snd,dot_smul,RingHom.id_apply,smul_eq_mul,mul_add]

/-- Tangent lengths are computed with the two canonical sums of squares. -/
def Kinetic (f : Fields → Fields) : Prop :=
  Differentiable ℝ f ∧ ∀ z w, radius (fderiv ℝ f z w) = radius w

lemma contracting {f : Fields → Fields} (h : Kinetic f) (x y : Fields) :
    radius (f x - f y) ≤ radius (x-y) := by
  let d := f x - f y
  let p := fun t : ℝ => y + t • (x-y)
  let A := LinearMap.toContinuousLinearMap (testLinear d)
  let F := fun t : ℝ => A (f (p t))
  let D := fun t : ℝ => A (fderiv ℝ f (p t) (x-y))
  have hd (t : ℝ) : HasDerivAt F (D t) t := by
    have ep : HasDerivAt p (x-y) t := by
      simpa only [one_smul] using (((hasDerivAt_id' t).smul_const (x-y)).const_add y)
    exact A.hasFDerivAt.comp_hasDerivAt t (((h.1 (p t)).hasFDerivAt).comp_hasDerivAt t ep)
  have hc : Continuous F := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  obtain ⟨t,_,ht⟩ := exists_hasDerivAt_eq_slope F D (show (0:ℝ) < 1 by norm_num)
    hc.continuousOn (fun s _ => hd s)
  have h1 : p 1 = x := by simp [p]
  have h0 : p 0 = y := by simp [p]
  simp only [F,h1,h0,sub_zero,div_one,← map_sub] at ht
  let w := fderiv ℝ f (p t) (x-y)
  change product w d = product d d at ht
  have he : product d d = radius d := by rw [product,dot_self,dot_self]; rfl
  have hw : radius w = radius (x-y) := h.2 _ _
  have hn : 0 ≤ radius (w-d) := add_nonneg (nn _) (nn _)
  rw [prod_sub,ht,he,hw] at hn
  change radius d ≤ _
  linarith

def Canonical (f : Fields ≃ Fields) : Prop :=
  Kinetic f ∧ Differentiable ℝ f.symm

theorem global_distance {f : Fields ≃ Fields} (h : Canonical f) (x y : Fields) :
    radius (f x - f y) = radius (x-y) := by
  have hi : Kinetic f.symm := by
    refine ⟨h.2,fun z w => ?_⟩
    have e := fderiv_comp z (h.1.1 (f.symm z)) (h.2 z)
    rw [show (⇑f ∘ ⇑f.symm) = id by funext u; simp,fderiv_id] at e
    rw [← h.1.2 (f.symm z) (fderiv ℝ (⇑f.symm) z w),← ContinuousLinearMap.comp_apply,← e]
    rfl
  exact le_antisymm (contracting h.1 x y) (by simpa using contracting hi (f x) (f y))

theorem kinetic_no_go {v a b l M g k : ℝ} {f : Fields ≃ Fields}
    (ha : 0 < a) (hl : 0 < l) (hM : 0 < M) (hg : 0 < g) (hk : 0 ≤ k)
    (hf : Canonical f) (he : ∀ z, energy v a b l M g k (f z) = energy v a b l M g k z)
    (δ : ℝ) (z : Fields) :
    shifted v a b l M g k δ (f z) = shifted v a b l M g k δ z :=
  (no_go ha hl hM hg hk (f := ⇑f) ⟨f.surjective,global_distance hf,he⟩ δ).2.2 z

end MAAT.Heavy
