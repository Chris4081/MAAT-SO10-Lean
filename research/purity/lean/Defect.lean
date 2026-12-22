import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic
noncomputable section
namespace SharedR
set_option maxHeartbeats 4200000

-- P = hole sum of squares on the first four orbitals.
-- U,V = within-block variances; S4,S6 = block occupation sums of squares.
theorem variance (L P U V S4 S6 : ℝ)
    (level : S4+S6=56/27) (holes : P=4-2*L+S4)
    (first : U=S4-L^2/4) (second : V=S6-(4-L)^2/6) :
    U+V=8/9*(8/3-L)-5/12*(8/3-L)^2 ∧
    P+V=4-2*L+56/27-(4-L)^2/6 := by
  constructor <;> linarith

-- The two block losses are M and R. No positivity is needed for the identity.
theorem defect (W L P m v y V M R : ℝ)
    (data : P+V=4-2*L+56/27-(4-L)^2/6)
    (blocks : W=m^2+v^2+y^2)
    (top : M=(6-L)^2-12*m^2) (deletion : R=P-v^2-2*y^2) :
    12*(W-31/27)=16*(8/3-L)+6*v^2-(M+6*V+6*R) := by
  linarith only [data,blocks,top,deletion]

theorem target_iff (W L v V M R p : ℝ)
    (identity : 12*(W-31/27)=16*(8/3-L)+6*v^2-(M+6*V+6*R))
    (trace : 972*p=58+27*W) :
    p ≤ 89/972 ↔ 16*(8/3-L)+6*v^2 ≤ M+6*V+6*R := by
  constructor <;> intro h <;> linarith

theorem boundary (W L v V M R p : ℝ)
    (identity : 12*(W-31/27)=16*(8/3-L)+6*v^2-(M+6*V+6*R))
    (trace : 972*p=58+27*W) (occ : L=8/3) (even : v=0)
    (hv : 0 ≤ V) (hm : 0 ≤ M) (hr : 0 ≤ R) : p ≤ 89/972 := by
  apply (target_iff _ _ _ _ _ _ _ identity trace).mpr
  rw [even,occ]
  linarith
#print axioms variance
#print axioms defect
#print axioms target_iff
#print axioms boundary
end SharedR
