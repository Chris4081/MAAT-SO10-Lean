import Dual89.Targets
noncomputable section
namespace Dual89
open BFProj FourCut Purity16 Fock16
set_option maxHeartbeats 4800000

open Paper16 Attack91

/-- This threshold is exact for the quadratic envelope. -/
def cutoff : ℝ := (72-Real.sqrt 1064)/15

theorem boundary : cap cutoff = 32/27 ∧ 2.62539914 < cutoff ∧ cutoff < 2.62539915 := by
  have sq := Real.sq_sqrt (show (0:ℝ) ≤ 1064 by norm_num)
  have lower : (32.61901275:ℝ) < Real.sqrt 1064 := by
    by_contra! h
    linarith only [sq,pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2]
  have upper : Real.sqrt 1064 < 32.6190129 := by
    by_contra! h
    linarith only [sq,pow_le_pow_left₀ (by norm_num) h 2]
  unfold cap cutoff
  exact ⟨by linarith only [sq], by linarith only [upper],by linarith only [lower]⟩

theorem threshold (x : Input) (unit : ∑ i, ‖x i‖^2 = 1) (p : P₁ x = 7/54)
    (lo : cutoff ≤ L₄ x) : 972*P₂ x < 90 := by
  rcases (variance x unit p).2.eq_or_lt with l|l
  · linarith only [endpoint89 x unit p l]
  have g := strict x unit p l
  have a := (mono lo (by linarith only [l])).trans_eq boundary.1
  linarith only [g,a,Attack91.score x unit p]

theorem global_result :
    (∃ m : ℝ, IsGreatest {q : ℝ | ∃ x : Input, (∑ i, ‖x i‖^2) = 1 ∧ P₁ x = 7/54 ∧ P₂ x = q} m ∧
      89/972 ≤ m ∧ m < (907/10)/972) ∧
    IsGreatest {q : ℝ | ∃ x : Input, (∑ i, ‖x i‖^2) = 1 ∧ P₁ x = 7/54 ∧ L₄ x = 8/3 ∧
      P₂ x = q} (89/972) ∧
    ∀ x : Input, (∑ i, ‖x i‖^2) = 1 → P₁ x = 7/54 →
      972*P₂ x ≤ 89+27*distanceSq x+(3645/512)*distanceSq x^2 ∧
      (90 ≤ 972*P₂ x → L₄ x < cutoff ∧ remaining90 x) ∧
      (89 < 972*P₂ x → remaining89 x) := by
  refine ⟨Attack90.maximum907,maximum_at_endpoint,?_⟩
  intro x n p
  refine ⟨modulus x n p,fun h => ⟨lt_of_not_ge (fun e => (not_lt.mpr h) (threshold x n p e)),
    necessary90 x n p h⟩,?_⟩
  intro h
  exact ⟨((variance x n p).2).lt_of_ne (fun l => (not_le.mpr h) (endpoint89 x n p l)),
    fun lo => lt_of_not_ge fun t => (not_lt.mpr h.le) (mixed89 x n p lo t)⟩

end Dual89
#print axioms Dual89.boundary
#print axioms Dual89.threshold
#print axioms Dual89.global_result
