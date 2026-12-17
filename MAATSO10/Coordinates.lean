import MAATSO10.Four

/-! Exact integer coordinates, using the bit mask of a subset of {0,...,9}.
The tag bridge connects the kernel computations to the real 210-dimensional space. -/
namespace MAAT

def wt (a : Axis) : ℕ := 2 ^ a.val
noncomputable def integerForm (f : ℕ → ℤ) : Four := fun s => (f (∑ i ∈ s.val, wt i) : ℝ)
def qZ (f : ℕ → ℤ) (i j : PairIx) : ℤ :=
  sgn4 i.1 i.2 j.1 j.2 * f (wt i.1+wt i.2+wt j.1+wt j.2)
def squareZ (f : ℕ → ℤ) (i j : PairIx) : ℤ := ∑ k, qZ f i k * qZ f j k

theorem entry_cast (f : ℕ → ℤ) (i j : PairIx) :
    Q (integerForm f) i j = (qZ f i j : ℝ) := by
  obtain ⟨a,b⟩ := i
  obtain ⟨c,d⟩ := j
  simp only [Q, e, qZ, Int.cast_mul]
  have self : ∀ i, cmp i i = 0 := by intro i; simp [cmp]
  by_cases hab : a = b
  · simp [hab, sgn4, self]
  by_cases hac : a = c
  · simp [hac, sgn4, self]
  by_cases had : a = d
  · simp [had, sgn4, self]
  by_cases hbc : b = c
  · simp [hbc, sgn4, self]
  by_cases hbd : b = d
  · simp [hbd, sgn4, self]
  by_cases hcd : c = d
  · simp [hcd, sgn4, self]
  have size : ({a,b,c,d} : Finset Axis).card = 4 := by
    simp [Finset.card_insert_of_notMem, hab,hac,had,hbc,hbd,hcd]
  simp [pick, size, integerForm, hab,hac,had,hbc,hbd,hcd, add_assoc]

theorem gram_cast (f : ℕ → ℤ) (i j : PairIx) :
    gram (Q (integerForm f)) i j = (squareZ f i j : ℝ) := by
  simp only [gram, squareZ, entry_cast, Int.cast_sum, Int.cast_mul]

def nZ (f : ℕ → ℤ) : ℤ := ∑ i, ∑ j, (qZ f i j)^2
def cZ (f : ℕ → ℤ) : ℤ := ∑ i, ∑ j, squareZ f i j * qZ f i j
def tZ (f : ℕ → ℤ) : ℤ := ∑ i, ∑ j, (squareZ f i j)^2

theorem norm_castZ (f : ℕ → ℤ) : N (integerForm f) = (nZ f : ℝ) / 24 := by
  simp only [N, sqNorm, nZ, entry_cast, Int.cast_sum, Int.cast_pow]
theorem cube_castZ (f : ℕ → ℤ) : C (integerForm f) = (cZ f : ℝ) / 8 := by
  simp only [C, cZ, gram_cast, entry_cast, Int.cast_sum, Int.cast_mul]
theorem fourth_castZ (f : ℕ → ℤ) : tr4 (integerForm f) = (tZ f : ℝ) / 16 := by
  simp only [tr4, sqNorm, tZ, gram_cast, Int.cast_sum, Int.cast_pow]

def simpleCoeff (k : ℕ) : ℤ := if k = 15 then 1 else 0
def cayleyCoeff (k : ℕ) : ℤ :=
  if k == 15 || k == 51 || k == 195 || k == 85 || k == 170 ||
     k == 60 || k == 204 || k == 240 then 1
  else if k == 165 || k == 153 || k == 105 || k == 150 || k == 102 || k == 90 then -1
  else 0
noncomputable def unitBlade : Four := integerForm simpleCoeff
noncomputable def phi : Four := integerForm cayleyCoeff
noncomputable def X₀ (v : ℝ) : Four := v • unitBlade

end MAAT
