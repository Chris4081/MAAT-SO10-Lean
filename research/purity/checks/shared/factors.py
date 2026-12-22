"""Generate explicit small pair blocks with elementary sum-of-squares witnesses."""
from itertools import combinations
from pathlib import Path
src="""import Mathlib.Analysis.Complex.Basic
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

"""
for n,f in [(2,'1'),(3,'4/3'),(4,'3/2')]:
 pairs=list(combinations(range(n),2))
 val=' +\n  '.join(f'‖a {i} * z {j} + a {j} * z {i}‖^2' for i,j in pairs)
 xn=',\n    '.join(f'edge (a {i}) (a {j}) (z {i}) (z {j})' for i,j in pairs)
 s1=',\n    '.join(f'sq_nonneg (‖a {i}‖*‖z {i}‖-‖a {j}‖*‖z {j}‖)' for i,j in pairs)
 s2=',\n    '.join(f'sq_nonneg (‖a {i}‖*‖z {j}‖-‖a {j}‖*‖z {i}‖)' for i,j in pairs)
 src+=f"""def out{n} (a z : Fin {n} → ℂ) := {val}

theorem factor{n} (a z : Fin {n} → ℂ) (h : mass a ≤ 1) :
    out{n} a z ≤ ({f} : ℝ)*mass z := by
  have t := mul_le_mul_of_nonneg_right h (show 0 ≤ mass z from Finset.sum_nonneg fun i _ => sq_nonneg _)
  have m (x : Fin {n} → ℂ) : mass x = {" + ".join(f"‖x {i}‖^2" for i in range(n))} := by
    simp [mass, Fin.sum_univ_succ]{"; ring" if n>2 else ""}
  rw [m,m] at t
  rw [m]
  unfold out{n}
  linarith only [t,
    {xn},
    {s1},
    {s2}]

"""
src+=''.join('#print axioms '+t+'\n' for t in ['single','factor2','factor3','factor4'])
Path('Factors.lean').write_text(src+'end SharedJ\n')
