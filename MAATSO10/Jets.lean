import MAATSO10.Four
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! The jet statements are equalities of continuous multilinear maps,
not just repeated derivatives along a selected line. -/
noncomputable section
namespace MAAT

theorem smoothQ (i j : PairIx) (n : ℕ) :
    ContDiff ℝ n (fun x => Q x i j) := by
  unfold Q e pick
  split
  · exact contDiff_const.mul (contDiff_apply ℝ ℝ _)
  · exact contDiff_const

theorem smoothGram (i j : PairIx) (n : ℕ) :
    ContDiff ℝ n (fun x => gram (Q x) i j) :=
  ContDiff.sum fun k _ => (smoothQ i k n).mul (smoothQ j k n)

theorem smoothC (n : ℕ) : ContDiff ℝ n C :=
  (ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
    (smoothGram i j n).mul (smoothQ i j n)).div_const _

theorem smoothN (n : ℕ) : ContDiff ℝ n N :=
  (ContDiff.sum fun i _ => ContDiff.sum fun j _ => (smoothQ i j n).pow 2).div_const _

theorem smoothP (n : ℕ) : ContDiff ℝ n P :=
  (contDiff_const.mul ((smoothN n).pow 2)).sub
     ((ContDiff.sum fun i _ => ContDiff.sum fun j _ => (smoothGram i j n).pow 2).div_const _)

theorem smoothV (v a b l : ℝ) (n : ℕ) : ContDiff ℝ n (V v a b l) :=
  ((contDiff_const.mul (((smoothN n).sub contDiff_const).pow 2)).add
    (contDiff_const.mul (smoothP n))).add (contDiff_const.mul (smoothC n))

section General
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def SameJet (k : ℕ) (f g : E → ℝ) (x : E) : Prop :=
  ∀ n : ℕ, n ≤ k → iteratedFDeriv ℝ n f x = iteratedFDeriv ℝ n g x

theorem square_vanishes {f : E → ℝ} {x : E} (h : ∀ n : ℕ, ContDiff ℝ n f)
    (h₀ : f x = 0) (h₁ : fderiv ℝ f x = 0) (n : ℕ) (hn : n ≤ 3) :
    iteratedFDeriv ℝ n (fun y => f y * f y) x = 0 := by
  have small : ∀ i : ℕ, i ≤ 1 → iteratedFDeriv ℝ i f x = 0 := by
    intro i hi
    interval_cases i
    · ext m; simp [iteratedFDeriv_zero_apply, h₀]
    · ext m; simp [iteratedFDeriv_one_apply, h₁]
  apply norm_le_zero_iff.mp
  refine (norm_iteratedFDeriv_mul_le (h n) (h n) x le_rfl).trans ?_
  apply le_of_eq
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i ≤ 1
  · simp [small i hi]
  · simp [small (n-i) (by omega)]

theorem square_preserves_jet {f g : E → ℝ} {x : E} (c : ℝ)
    (hf : ∀ n : ℕ, ContDiff ℝ n f) (hg : ∀ n : ℕ, ContDiff ℝ n g)
    (h₀ : g x = 0) (h₁ : fderiv ℝ g x = 0) :
    SameJet 3 (fun y => f y + c * (g y)^2) f x := by
  intro n hn
  have sq : ContDiff ℝ n (fun y => g y * g y) := (hg n).mul (hg n)
  simp only [pow_two]
  change iteratedFDeriv ℝ n (f + c • (fun y => g y * g y)) x = _
  rw [iteratedFDeriv_add_apply (g := c • (fun y => g y * g y)) (hf n).contDiffAt (sq.const_smul c).contDiffAt,
      iteratedFDeriv_const_smul_apply sq.contDiffAt, square_vanishes hg h₀ h₁ n hn,
      smul_zero, add_zero]

end General

theorem cubic_match (v a b l K : ℝ) {x : Four} (h₀ : C x = 0) (h₁ : fderiv ℝ C x = 0) :
    SameJet 3 (Vhat v a b l K) (V v a b l) x :=
  square_preserves_jet _ (smoothV v a b l) smoothC h₀ h₁

end MAAT
