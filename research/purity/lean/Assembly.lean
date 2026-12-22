import Groups
import Envelope
noncomputable section
namespace VB
open SharedJ
set_option maxHeartbeats 4800000

-- Grouped inputs in sector one. Two triples are blocked at 4 and six at 1,2,3.
structure Triads (n : ℕ) (L s : ℝ) where
  a : Fin n → Fin 3 → ℂ
  z : Fin n → Fin 3 → ℂ
  un : ∀ i, mass (a i) ≤ 1
  top : ∀ i, ‖a i 0‖^2+‖a i 1‖^2 ≤ L
  low : ∀ i, ‖a i 2‖^2 ≤ s
def Triads.source {n : ℕ} {L s : ℝ} (g : Triads n L s) := ∑ i, mass (g.z i)
def Triads.target {n : ℕ} {L s : ℝ} (g : Triads n L s) := ∑ i, out3 (g.a i) (g.z i)
theorem grouped {n : ℕ} {L s : ℝ} (g : Triads n L s) :
    0 ≤ g.source ∧ g.target ≤ rate L s*g.source := by
  constructor
  · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  · unfold Triads.source Triads.target
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => triBlock _ _ _ _ (g.un i) (g.top i) (g.low i)

-- Every input without a full pair has at most one available position.
theorem singles (a z : Fin 24 → ℂ) (L : ℝ) (cap : ∀ i, ‖a i‖^2 ≤ L) :
    (∑ i, ‖a i*z i‖^2) ≤ L*mass z := by
  unfold mass
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [norm_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right (cap i) (sq_nonneg _)

-- The two complex lists for the same middle sector use different groupings.
-- Their norm identities are explicit transfer hypotheses.
theorem assembly (L s t K d j f x y R : ℝ)
    (nn : 0 ≤ t) (ord : t ≤ s) (h : L+s+t=1) (ll : 0 ≤ L)
    (g : Triads 2 L s) (o : Triads 6 L t)
    (a z : Fin 24 → ℂ) (vac : ∀ i, ‖a i‖^2 ≤ L)
    (u v : Fin 6 → V) (hr : 0 ≤ R)
    (ha : ∑ i, ‖u i‖^2 = g.source+R)
    (hb : ∑ i, ‖v i‖^2 = o.source+mass z-R)
    (total : d=x^2+y^2+g.source+(o.source+mass z))
    (cap : g.target+o.target+(∑ i, ‖a i*z i‖^2) ≤ K*(g.source+(o.source+mass z)))
    (prod : j ≤ L*x^2+(g.target+o.target+(∑ i, ‖a i*z i‖^2))+K*y^2)
    (pair : f ≤ 2*x*y+2*‖∑ i, wedge (u i) (v i)‖) :
    Nonempty (Pieces L K d j f) := by
  obtain ⟨leK,ba,aa,ab⟩ := rates L s t nn ord h ll
  obtain ⟨low,high⟩ := direct u v _ _ _ hr ha hb
  have nz : 0 ≤ mass z := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨⟨x,y,g.source,o.source+mass z,rate L s,rate L t,_,_,
    ⟨(grouped g).1,add_nonneg (grouped o).1 nz⟩,⟨ba,aa,ab⟩,total,?_,cap,prod,pair,low,high⟩⟩
  linarith only [(grouped g).2,(grouped o).2,singles a z L vac,
    mul_le_mul_of_nonneg_right leK nz]
#print axioms grouped
#print axioms singles
#print axioms assembly
end VB
