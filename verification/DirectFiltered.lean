import MAATSO10.Coordinates
/-!
Independent kernel reduction of the six statements in tools/Direct.lean.
For the two higher moments erase zero products from the inner sum. The filter
is computed from the coordinates themselves. No row tables are imported.
-/
namespace MAAT
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
set_option Elab.async false

private def rawDot (f : ℕ → ℤ) (i j : PairIx) : ℤ :=
  ∑ k ∈ Finset.univ.filter (fun k : PairIx => qZ f i k ≠ 0), qZ f i k * qZ f j k

private theorem rawDot_eq (f : ℕ → ℤ) (i j : PairIx) : squareZ f i j = rawDot f i j := by
  unfold squareZ rawDot
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : qZ f i k = 0 <;> simp [h]

theorem phiN : nZ cayleyCoeff = 336 := by decide +kernel

theorem phiC : cZ cayleyCoeff = 1344 := by
  simp only [cZ, rawDot_eq]
  decide +kernel

theorem phiT : tZ cayleyCoeff = 9408 := by
  simp only [tZ, rawDot_eq]
  decide +kernel

theorem unitN : nZ simpleCoeff = 24 := by decide +kernel

theorem unitC : cZ simpleCoeff = 0 := by
  simp only [cZ, rawDot_eq]
  decide +kernel

theorem unitT : tZ simpleCoeff = 96 := by
  simp only [tZ, rawDot_eq]
  decide +kernel

#print axioms MAAT.phiN
#print axioms MAAT.phiC
#print axioms MAAT.phiT
#print axioms MAAT.unitN
#print axioms MAAT.unitC
#print axioms MAAT.unitT
end MAAT
