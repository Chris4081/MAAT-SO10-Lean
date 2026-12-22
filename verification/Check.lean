import MAATSO10.Paper
open MAAT Matrix Filter
open scoped Matrix Topology
namespace Review

-- A relation on coordinates must actually implement every group element.
theorem action (g : Rotation) (orth : gᵀ * g = 1) (det : g.det = 1) (x : Four) :
    ∃! y, Moves g x y := by
  refine ⟨changeAxes gᵀ x, ⟨orth, det, ?_⟩, ?_⟩
  · rw [change_op, lift_trans, Matrix.transpose_transpose]
  · intro y hy
    apply op_injective
    rw [hy.2.2, change_op, lift_trans, Matrix.transpose_transpose]

def SOInv (F : Four → ℝ) :=
  ∀ (g : Rotation), gᵀ * g = 1 → g.det = 1 → ∀ x, F (changeAxes gᵀ x) = F x

theorem inv_iff (F : Four → ℝ) : Invariant F ↔ SOInv F := by
  constructor
  · intro hf g u d x
    exact hf g x _ ⟨u,d,by rw [change_op, lift_trans, Matrix.transpose_transpose]⟩
  · intro hf g x y h
    have hy : y = changeAxes gᵀ x := by
      apply op_injective
      rw [h.2.2, change_op, lift_trans, Matrix.transpose_transpose]
    rw [hy]
    exact hf g h.1 h.2.1 x

-- Express the orbit by its two scalar equations and degree via a polynomial.
def cap (n : ℕ) (F : Four → ℝ) :=
  ∃ p : MvPolynomial Blade ℝ, p.totalDegree ≤ n ∧ ∀ x, MvPolynomial.eval x p = F x
def jet (v : ℝ) (F G : Four → ℝ) :=
  ∀ x, (N x = v^2 ∧ D x = 0) → ∀ j : ℕ, j ≤ 3 →
    iteratedFDeriv ℝ j F x = iteratedFDeriv ℝ j G x

theorem contract (v a b l : ℝ) (hv : 0 < v) (ha : 0 < a) (hl : 0 < l)
    (lo : Real.sqrt 14 / 4 < |b| / a) (hi : |b| / a < 8 / 3) :
    V v a b l (XC v b) < V v a b l (X₀ v) ∧
    IsLeast {n : ℕ | ∃ F : Four → ℝ, (SOInv F ∧ (∀ y, F (X₀ v) ≤ F y) ∧
      iteratedFDeriv ℝ 2 F (X₀ v) = iteratedFDeriv ℝ 2 (V v a b l) (X₀ v)) ∧ cap n F} 6 ∧
    IsLeast {n : ℕ | ∃ F : Four → ℝ, (SOInv F ∧ (∀ y, F (X₀ v) ≤ F y) ∧
      jet v F (V v a b l)) ∧ cap n F} 6 ∧
    ∃ k₀ : ℝ, 0 ≤ k₀ ∧ ∀ k > k₀,
      let F := fun x => V v a b l x + (k/v^2)*(C x)^2
      (SOInv F ∧ (∀ y, F (X₀ v) ≤ F y) ∧ jet v F (V v a b l)) ∧
      (∀ x, (∀ y, F x ≤ F y) ↔ N x = v^2 ∧ D x = 0) ∧ cap 6 F ∧ ¬ cap 5 F := by
  refine ⟨cayley_counterexample ⟨hv,ha,hl,lo,hi⟩, ?_⟩
  simpa only [inv_iff, orbit_iff hv, jet, cap, DegreeLE] using paper_v11 v a b l hv ha hl lo hi

-- Strengthen the local interface without a new Taylor or spectral calculation.
theorem strict_local {v a b l : ℝ} (h : Conditions v a b l) {x : Four} (hx : Orbit v x) :
    ∀ᶠ y in 𝓝 x, ¬ Orbit v y → V v a b l x < V v a b l y := by
  obtain ⟨hv,ha,hl,lo,hi⟩ := h
  let c := (a + 3*|b|/8)/2
  have hc : 0 < c := by unfold c; positivity
  have hhi := (div_lt_iff₀ ha).mp hi
  have hca : c < a := by unfold c; linarith
  have h' : Conditions v c b (l/2) := by
    refine ⟨hv,hc,by positivity, (lt_div_iff₀ hc).mpr ?_, (div_lt_iff₀ hc).mpr ?_⟩
    · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hca.le (by positivity)) ((lt_div_iff₀ ha).mp lo)
    · unfold c; linarith
  filter_upwards [local_orbit h' x hx] with y hy
  intro off
  have hp := base_pos_off (sub_pos.mpr hca) (half_pos hl) wedge_le_defect (zero_defect hv) off
  obtain ⟨n,t,p⟩ := on_orbit hx
  unfold base at hp
  unfold V at hy ⊢
  rw [n,t,p]
  linarith only [hy,hp]

#print MAAT.Conditions
#print MAAT.Moves
#print MAAT.Invariant
#print MAAT.DegreeLE
#print MAAT.V
#print MAAT.LocalOrbit
#check MAAT.paper_v11
#check Review.contract
#check Review.strict_local
#print axioms MAAT.admissible_example
#print axioms MAAT.rank_four
#print axioms MAAT.cayley_counterexample
#print axioms MAAT.orbit_iff
#print axioms MAAT.quartic_bounds
#print axioms MAAT.exterior_identity
#print axioms MAAT.minimal_hessian_bound
#print axioms MAAT.minimal_jet_bound
#print axioms MAAT.stabilization
#print axioms MAAT.theorem_one
#print axioms MAAT.paper_v11
#print axioms Review.action
#print axioms Review.inv_iff
#print axioms Review.contract
#print axioms Review.strict_local
end Review
