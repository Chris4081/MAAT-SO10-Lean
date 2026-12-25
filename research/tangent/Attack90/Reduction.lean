import Attack90.Window
import Attack90.Control
import Attack90.Spectrum
import Proj90.Control

/-! Reduction and negative controls for 90. Neither side of the
equivalence below is asserted as an unconditional theorem. -/
noncomputable section
namespace Attack90
open Fock16 FourCut Purity16 Paper16 Attack91 CPair
set_option maxHeartbeats 4200000

theorem target_iff :
    (∀ x : Input, (∑ i, ‖x i‖^2) = 1 → P₁ x = 7/54 → 972*P₂ x < 90) ↔
    (∀ y : Space, grade 4 y → ‖y‖^2=1 → Antitone (occ y) → Diagonal y →
      p₁ (tensor y) = 7/54 → zone y → wt (coeff y) < 32/27) := by
  constructor
  · intro h y hy n _ _ p _
    obtain ⟨x,rfl⟩ := load_surj y hy
    have unit := (load_norm x).symm.trans n
    change P₁ x = 7/54 at p
    rw [CPair.weight,fock_purity (load x) (load_grade _) n]
    change 2-32*P₁ x+36*P₂ x < 32/27
    linarith only [h x unit p,p]
  intro hl x unit p
  by_contra! h
  obtain ⟨U,hu,hx,n,_,o,_,_,diag,_,lo,_,reg⟩ := reduce90 x unit p h
  have py : P₁ (Cut16.move U x) = 7/54 := (Cut16.unchanged U hu x).1.trans p
  exact (not_lt.mpr lo) (hl _ hx n o diag py reg)

theorem excludes_control (y : Space) (hy : grade 4 y) (n : ‖y‖^2=1)
    (degree : occupation y = 904/345) (bottom : tail y = 236/1035)
    (mixed : Vout y ≤ 0.148) : wt (coeff y) < 32/27 := by
  by_contra! h
  have c := (gate y hy n h).2.2.2.2.2.1
  exact (not_lt.mpr mixed) (c (by rw [degree]; norm_num) (by rw [bottom]; norm_num))

end Attack90
#print axioms Attack90.target_iff
#print axioms Attack90.excludes_control
