import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
noncomputable section
namespace SharedJ
set_option maxHeartbeats 6500000

def mass {n : ℕ} (a : Fin n → ℂ) := ∑ i, ‖a i‖^2

-- The two summands in a full-pair output can have arbitrary phases.
theorem edge (a b c d : ℂ) :
    ‖a*d+b*c‖^2 ≤ (‖a‖*‖d‖+‖b‖*‖c‖)^2 := by
  apply pow_le_pow_left₀ (norm_nonneg _)
  simpa only [norm_mul] using norm_add_le (a*d) (b*c)

theorem single {n : ℕ} (a : Fin n → ℂ) (z : ℂ) (h : mass a ≤ 1) :
    (∑ i, ‖a i * z‖^2) ≤ ‖z‖^2 := by
  simp only [norm_mul,mul_pow,← Finset.sum_mul]
  simpa only [one_mul,mass] using mul_le_mul_of_nonneg_right h (sq_nonneg ‖z‖)

def out2 (a z : Fin 2 → ℂ) := ‖a 0 * z 1 + a 1 * z 0‖^2

theorem factor2 (a z : Fin 2 → ℂ) (h : mass a ≤ 1) :
    out2 a z ≤ (1 : ℝ)*mass z := by
  have t := mul_le_mul_of_nonneg_right h (show 0 ≤ mass z from Finset.sum_nonneg fun i _ => sq_nonneg _)
  have m (x : Fin 2 → ℂ) : mass x = ‖x 0‖^2 + ‖x 1‖^2 := by
    simp [mass, Fin.sum_univ_succ]
  rw [m,m] at t
  rw [m]
  unfold out2
  linarith only [t,
    edge (a 0) (a 1) (z 0) (z 1),
    sq_nonneg (‖a 0‖*‖z 0‖-‖a 1‖*‖z 1‖),
    sq_nonneg (‖a 0‖*‖z 1‖-‖a 1‖*‖z 0‖)]

def out3 (a z : Fin 3 → ℂ) := ‖a 0 * z 1 + a 1 * z 0‖^2 +
  ‖a 0 * z 2 + a 2 * z 0‖^2 +
  ‖a 1 * z 2 + a 2 * z 1‖^2

theorem factor3 (a z : Fin 3 → ℂ) (h : mass a ≤ 1) :
    out3 a z ≤ (4/3 : ℝ)*mass z := by
  have t := mul_le_mul_of_nonneg_right h (show 0 ≤ mass z from Finset.sum_nonneg fun i _ => sq_nonneg _)
  have m (x : Fin 3 → ℂ) : mass x = ‖x 0‖^2 + ‖x 1‖^2 + ‖x 2‖^2 := by
    simp [mass, Fin.sum_univ_succ]; ring
  rw [m,m] at t
  rw [m]
  unfold out3
  linarith only [t,
    edge (a 0) (a 1) (z 0) (z 1),
    edge (a 0) (a 2) (z 0) (z 2),
    edge (a 1) (a 2) (z 1) (z 2),
    sq_nonneg (‖a 0‖*‖z 0‖-‖a 1‖*‖z 1‖),
    sq_nonneg (‖a 0‖*‖z 0‖-‖a 2‖*‖z 2‖),
    sq_nonneg (‖a 1‖*‖z 1‖-‖a 2‖*‖z 2‖),
    sq_nonneg (‖a 0‖*‖z 1‖-‖a 1‖*‖z 0‖),
    sq_nonneg (‖a 0‖*‖z 2‖-‖a 2‖*‖z 0‖),
    sq_nonneg (‖a 1‖*‖z 2‖-‖a 2‖*‖z 1‖)]

def out4 (a z : Fin 4 → ℂ) := ‖a 0 * z 1 + a 1 * z 0‖^2 +
  ‖a 0 * z 2 + a 2 * z 0‖^2 +
  ‖a 0 * z 3 + a 3 * z 0‖^2 +
  ‖a 1 * z 2 + a 2 * z 1‖^2 +
  ‖a 1 * z 3 + a 3 * z 1‖^2 +
  ‖a 2 * z 3 + a 3 * z 2‖^2

theorem factor4 (a z : Fin 4 → ℂ) (h : mass a ≤ 1) :
    out4 a z ≤ (3/2 : ℝ)*mass z := by
  have t := mul_le_mul_of_nonneg_right h (show 0 ≤ mass z from Finset.sum_nonneg fun i _ => sq_nonneg _)
  have m (x : Fin 4 → ℂ) : mass x = ‖x 0‖^2 + ‖x 1‖^2 + ‖x 2‖^2 + ‖x 3‖^2 := by
    simp [mass, Fin.sum_univ_succ]; ring
  rw [m,m] at t
  rw [m]
  unfold out4
  linarith only [t,
    edge (a 0) (a 1) (z 0) (z 1),
    edge (a 0) (a 2) (z 0) (z 2),
    edge (a 0) (a 3) (z 0) (z 3),
    edge (a 1) (a 2) (z 1) (z 2),
    edge (a 1) (a 3) (z 1) (z 3),
    edge (a 2) (a 3) (z 2) (z 3),
    sq_nonneg (‖a 0‖*‖z 0‖-‖a 1‖*‖z 1‖),
    sq_nonneg (‖a 0‖*‖z 0‖-‖a 2‖*‖z 2‖),
    sq_nonneg (‖a 0‖*‖z 0‖-‖a 3‖*‖z 3‖),
    sq_nonneg (‖a 1‖*‖z 1‖-‖a 2‖*‖z 2‖),
    sq_nonneg (‖a 1‖*‖z 1‖-‖a 3‖*‖z 3‖),
    sq_nonneg (‖a 2‖*‖z 2‖-‖a 3‖*‖z 3‖),
    sq_nonneg (‖a 0‖*‖z 1‖-‖a 1‖*‖z 0‖),
    sq_nonneg (‖a 0‖*‖z 2‖-‖a 2‖*‖z 0‖),
    sq_nonneg (‖a 0‖*‖z 3‖-‖a 3‖*‖z 0‖),
    sq_nonneg (‖a 1‖*‖z 2‖-‖a 2‖*‖z 1‖),
    sq_nonneg (‖a 1‖*‖z 3‖-‖a 3‖*‖z 1‖),
    sq_nonneg (‖a 2‖*‖z 3‖-‖a 3‖*‖z 2‖)]

#print axioms single
#print axioms factor2
#print axioms factor3
#print axioms factor4
end SharedJ
