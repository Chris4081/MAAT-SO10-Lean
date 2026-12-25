import TTest

noncomputable section
namespace FT
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single Rest BasisF Finset LinearF Audit FrameBudget
open scoped InnerProductSpace ComplexConjugate Matrix
set_option maxHeartbeats 6500000
set_option maxRecDepth 4600

def edgeForm (x : Input) (k : ℝ) (u : Input) (a : ℝ) :=
  Kform x k u u + 2*a*fderiv ℝ level x u

/-- Negative index one, in terms of restrictions to lines and planes. -/
def indexOne (x : Input) (k : ℝ) :=
  (∃ u a, edgeForm x k u a < 0) ∧ ∀ u v a b, ∃ r t : ℝ,
    (r ≠ 0 ∨ t ≠ 0) ∧ 0 ≤ edgeForm x k (r • u+t • v) (r*a+t*b)

theorem index_iff (x : Input) (k : ℝ) (n : N x = 1) (p : P₁ x = 7/54)
    (q : 58 < 972*P₂ x) : indexOne x k ↔ PairProbe.LevelSign x k := by
  obtain ⟨v,hv⟩ := nonsingular x n p q
  rw [normalResponse,directional_critical level smooth_level] at hv
  let f := fderiv ℝ level x
  let b := (-1-Kform x k v v)/(2*f v)
  have z : edgeForm x k v b = -1 := by
    have e : b*(2*f v) = -1-Kform x k v v := div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hv)
    unfold edgeForm
    unfold f at e
    linarith
  constructor
  · intro test0 w hw
    rw [normalResponse,directional_critical level smooth_level] at hw
    let a := -(Kform x k w v)/(f v)
    have h : a*(f v) = -(Kform x k w v) := div_mul_cancel₀ _ hv
    unfold f at h
    obtain ⟨r,t,ne,hit⟩ := test0.2 w v a b
    have e : edgeForm x k (r • w+t • v) (r*a+t*b) = r^2*Kform x k w w - t^2 := by
      unfold edgeForm at z ⊢
      simp only [map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
        smul_eq_mul,hw,k_symm x k v w]
      linarith only [congrArg (fun y => r*t*y) h,congrArg (fun y => t^2*y) z]
    rw [e,k_diag] at hit
    by_contra! hq
    rcases ne with hr|ht
    · nlinarith only [hit,sq_nonneg t,mul_pos (sq_pos_of_ne_zero hr) hq]
    · nlinarith only [hit,sq_pos_of_ne_zero ht,mul_nonneg (sq_nonneg r) hq.le]
  · intro ok
    refine ⟨⟨v,b,by linarith⟩,?_⟩
    intro u w a c
    have aux (r t : ℝ) (hr : r*f u + t*f w = 0) :
        0 ≤ edgeForm x k (r • u+t • w) (r*a+t*c) := by
      have he : fderiv ℝ level x (r • u + t • w) = 0 := by
        rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]; exact hr
      have ha := ok (r • u + t • w) (by rwa [normalResponse,directional_critical level smooth_level])
      rw [edgeForm,he,k_diag,mul_zero,add_zero]
      exact neg_nonneg.mpr ha
    by_cases h : f u = 0
    · exact ⟨1,0,Or.inl one_ne_zero,aux _ _ (by rw [h];ring)⟩
    exact ⟨-f w,f u,Or.inr h,aux _ _ (by ring)⟩

theorem bordered (x : Input) (k : ℝ) (n : N x = 1) (p : P₁ x = 7/54)
    (q : 58 < 972*P₂ x) (s : Slope x k) : indexOne x k ↔ (test x k).PosSemidef :=
  (index_iff x k n p q).trans (one_test x k n p s).symm

end FT
#check FT.index_iff
#print axioms FT.index_iff
#check FT.bordered
#print axioms FT.bordered
