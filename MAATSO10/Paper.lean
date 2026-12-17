import MAATSO10.Main
/-! Readable restatement of page 2. All additional definitions in the target
unfold definitionally. In particular there is no bound or rank hypothesis. -/
namespace MAAT

theorem admissible_example : Conditions 1 1 1 1 := by
  have hh := Real.sq_sqrt (show (0:ℝ) ≤ 14 by norm_num)
  norm_num [Conditions]
  nlinarith

theorem paper_v11 (v a b l : ℝ) (hv : 0 < v) (ha : 0 < a) (hl : 0 < l)
    (lo : Real.sqrt 14 / 4 < |b| / a) (hi : |b| / a < 8 / 3) :
    IsLeast {n : ℕ | ∃ F : Four → ℝ, (Invariant F ∧ (∀ y, F (X₀ v) ≤ F y) ∧
        iteratedFDeriv ℝ 2 F (X₀ v) = iteratedFDeriv ℝ 2 (V v a b l) (X₀ v)) ∧
        DegreeLE n F} 6 ∧
    IsLeast {n : ℕ | ∃ F : Four → ℝ, (Invariant F ∧ (∀ y, F (X₀ v) ≤ F y) ∧
        ∀ x, Orbit v x → ∀ j ≤ 3,
          iteratedFDeriv ℝ j F x = iteratedFDeriv ℝ j (V v a b l) x) ∧
        DegreeLE n F} 6 ∧
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ K > K₀,
      let F := fun x => V v a b l x + (K/v^2)*(C x)^2
      (Invariant F ∧ (∀ y, F (X₀ v) ≤ F y) ∧
        ∀ x, Orbit v x → ∀ j ≤ 3,
          iteratedFDeriv ℝ j F x = iteratedFDeriv ℝ j (V v a b l) x) ∧
      (∀ x, (∀ y, F x ≤ F y) ↔ Orbit v x) ∧
      DegreeLE 6 F ∧ ¬ DegreeLE 5 F :=
  theorem_one (v := v) (a := a) (b := b) (l := l) ⟨hv,ha,hl,lo,hi⟩

end MAAT
