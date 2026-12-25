import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace FT.Curve
set_option maxHeartbeats 2400000
def size (a u : ℝ) := a^2+9+2*u
def s (a u : ℝ) := 4*(a^2+3+u)^2+4*(4+u)^2+32
def w (a u : ℝ) := 12*a^2+8*a*u+48*a+4*u^2+16*u+120
def score (a u : ℝ) := 58 + 27*w a u / (size a u)^2
def overlap (a u : ℝ) := (3*a+9)/Real.sqrt (18*size a u)
def largeRoot (u : ℝ) :=
  Real.sqrt ((u+45+3*Real.sqrt (3*u^2+192*u+576))/13)

theorem root (u : ℝ) (hu : 0 ≤ u) :
    3 ≤ largeRoot u ∧ 27*s (largeRoot u) u = 56*(size (largeRoot u) u)^2 := by
  let v := Real.sqrt (3*u^2+192*u+576)
  have vs : v^2 = 3*u^2+192*u+576 := Real.sq_sqrt (by positivity)
  have vp : 0 ≤ v := Real.sqrt_nonneg _
  have ge : 24 ≤ v := by nlinarith
  have a : (largeRoot u)^2 = (u+45+3*v)/13 := Real.sq_sqrt (by positivity)
  constructor
  · have p : 0 ≤ largeRoot u := Real.sqrt_nonneg _
    nlinarith
  · unfold s size
    rw [a]
    linarith only [vs]

theorem sharp_identity (a u : ℝ) (mom : 27*s a u = 56*(size a u)^2) :
    27*w a u -31*(size a u)^2+48*((a-3)^2/2+2*u)*size a u =
    45*(a-3)^4+396*(a-3)^3+12*(a-3)^2*u+972*(a-3)^2+168*u^2 := by
  unfold s size at mom
  unfold w size
  linarith only [mom]

/-- Comparison with the particular reference. Identifying its distance
with the distance to the orbit for small u is a separate geometric step. -/
theorem sharp (u : ℝ) (hu : 0 < u) :
    let a := largeRoot u
    89 < score a u + 48*(2-2*overlap a u) := by
  intro a
  obtain ⟨ha,h⟩ := root u hu.le
  have p : 0 < size a u := by unfold size;positivity
  have v : 0 ≤ a-3 := sub_nonneg.mpr ha
  have g : 0 < 45*(a-3)^4+396*(a-3)^3+12*(a-3)^2*u+972*(a-3)^2+168*u^2 := by positivity
  rw [← sharp_identity a u h] at g
  have ss : 1-(overlap a u)^2 = ((a-3)^2/2+2*u)/size a u := by
    rw [overlap,div_pow,Real.sq_sqrt (by positivity)]
    field_simp
    unfold size
    ring
  have sm : 89 < score a u + 48*((a-3)^2/2+2*u)/size a u := by
    unfold score
    field_simp
    linarith only [g]
  rw [mul_div_assoc,← ss] at sm
  linarith only [sm,sq_nonneg (1-overlap a u)]
end FT.Curve
#check FT.Curve.root
#print axioms FT.Curve.root
#check FT.Curve.sharp_identity
#print axioms FT.Curve.sharp_identity
#check FT.Curve.sharp
#print axioms FT.Curve.sharp
