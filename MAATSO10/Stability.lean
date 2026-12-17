import MAATSO10.Compact
noncomputable section
namespace MAAT

def GlobalAt (F : Four → ℝ) (x : Four) : Prop := ∀ y, F x ≤ F y

def ExactGround (v : ℝ) (F : Four → ℝ) : Prop :=
  ∀ x, GlobalAt F x ↔ Orbit v x

theorem completed_square (v a b l K : ℝ) (x : Four) (hv : 0 < v) :
    4*K*v^2 * Vhat v a b l K x =
    v^2*(4*K*base v a l x - b^2*v^4) + (2*K*C x+b*v^3)^2 := by
  unfold base Vhat V
  field_simp
  ring

theorem raise_negative {v a b l K δ : ℝ} (hv : 0 < v) (hd : 0 < δ)
    (hk : b^2*v^4/(4*δ) < K) {x : Four} (hx : δ ≤ base v a l x) :
    0 < Vhat v a b l K x := by
  have hk0 := lt_of_le_of_lt (by positivity : 0 ≤ b^2*v^4/(4*δ)) hk
  have h : 0 < 4*K*base v a l x - b^2*v^4 := by
    linarith only [(div_lt_iff₀ (by positivity : 0 < 4*δ)).mp hk,
      mul_le_mul_of_nonneg_left hx hk0.le]
  apply pos_of_mul_pos_right _ (by positivity : 0 ≤ 4*K*v^2)
  rw [completed_square _ _ _ _ _ _ hv]
  exact add_pos_of_pos_of_nonneg (by positivity) (sq_nonneg _)

theorem stability_of_gap {v a b l K δ : ℝ} (h : Conditions v a b l)
    (bound : ∀ X, wedgeSq X ≤ D X) (zd : ZeroDefect v)
    (hd : 0 < δ) (hg : ∀ x, V v a b l x < 0 → δ ≤ base v a l x)
    (hk : b^2*v^4/(4*δ) < K) {x : Four} (hx : ¬ Orbit v x) :
    0 < Vhat v a b l K x := by
  have hv := h.1
  have hk0 := lt_of_le_of_lt (by positivity : 0 ≤ b^2*v^4/(4*δ)) hk
  by_cases hn : V v a b l x < 0
  · exact raise_negative hv hd hk (hg x hn)
  by_cases hc : C x = 0
  · simpa only [Vhat,V,hc,mul_zero,zero_pow (by decide : 2 ≠ 0),add_zero] using
      (show 0 < l*(N x-v^2)^2+a*P x from base_pos_off h.2.1 h.2.2.1 bound zd hx)
  · exact add_pos_of_nonneg_of_pos (le_of_not_gt hn)
      (mul_pos (div_pos hk0 (sq_pos_of_pos hv)) (sq_pos_of_ne_zero hc))

/-- The gap and compactness argument. The three geometric inputs are explicit. -/
theorem global_stability {v a b l : ℝ} (h : Conditions v a b l)
    (bound : ∀ X, wedgeSq X ≤ D X) (zd : ZeroDefect v) (loc : LocalOrbit v a b l) :
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ K > K₀, ExactGround v (Vhat v a b l K) := by
  obtain ⟨δ,hd,hg⟩ := positive_gap h bound zd loc
  refine ⟨b^2*v^4/(4*δ),by positivity,?_⟩
  intro K hk x
  constructor
  · intro hm
    by_contra hn
    have le := hm (X₀ v)
    rw [orbit_zero _ _ _ _ _ (reference_mem v)] at le
    exact (not_lt.mpr le) (stability_of_gap h bound zd hd hg hk hn)
  · intro hx y
    rw [orbit_zero _ _ _ _ _ hx]
    by_cases hy : Orbit v y
    · exact (orbit_zero _ _ _ _ _ hy).symm.le
    · exact (stability_of_gap h bound zd hd hg hk hy).le
end MAAT
