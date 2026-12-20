import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Paper89
-- Deficit for the one-singleton block, with m=4.
-- n=‖u‖², h=|⟨λ,u⟩|², d=Σ λᵢ²|uᵢ|², gain=‖ω∧α‖².
theorem singleton (n h d gain : ℝ)
    (formula : gain=n+h-2*d) (cs : h ≤ n) (var : h ≤ 4*d) :
    gain ≤ 3/2*n ∧ (gain=3/2*n ↔ h=n ∧ h=4*d) := by
  constructor
  · linarith
  constructor
  · intro; constructor <;> linarith
  · rintro ⟨_,_⟩; linarith

theorem three (n h d gain : ℝ) (form : gain ≤ n+h-2*d)
    (cs : h ≤ n) (var : h ≤ 3*d) : gain ≤ 4/3*n := by linarith

theorem defect (x y D W : ℝ)
    (occ : D=4*(4*x+6*y)^2-2*(4*x)^2-8*(x+3*y)^2)
    (sq : W=36*y^2+144*x*y) :
    3*D-4*W=72*(x-y)^2 := by rw [occ,sq]; ring

theorem classify (x y D W : ℝ)
    (occ : D=4*(4*x+6*y)^2-2*(4*x)^2-8*(x+3*y)^2)
    (sq : W=36*y^2+144*x*y) (n : 4*x+6*y=1) (eq : 3*D=4*W) :
    x=1/10 ∧ y=1/10 := by
  have z := defect x y D W occ sq
  have h : x=y := by
    by_contra hn
    linarith only [z,eq,sq_pos_of_ne_zero (sub_ne_zero.mpr hn)]
  constructor <;> linarith

theorem transfer (D W p1 p2 : ℝ) (d : D=4-16*p1) (w : W=2-32*p1+36*p2) :
    (4*W ≤ 3*D ↔ 36*p2 ≤ 1+20*p1) ∧ (4*W=3*D ↔ 36*p2=1+20*p1) := by
  constructor <;> constructor <;> intro <;> linarith
#print axioms singleton
#print axioms three
#print axioms defect
#print axioms classify
#print axioms transfer
end Paper89
