import Proof28.Phases
noncomputable section
namespace PairBox.Free
set_option maxHeartbeats 3000000

def reversed (t : ℝ) : PairAmp := ![-3*t,t,t,t,t,t,t,t,t,t]
def flipped (t : ℝ) : CPair := fun i => (reversed t i : ℂ)

theorem flip_witness (t : ℝ) (s : t^2=1/18) (p : 0 ≤ t) :
    Feasible (mag (flipped t)) ∧ cv (flipped t) = 65/972 ∧ penalty (flipped t) = 2/9 := by
  have m : mag (flipped t) = witness t := by
    funext i
    fin_cases i <;> simp [mag,flipped,reversed,witness,abs_of_nonneg p]
  have val : cv (flipped t) = 65/972 := by
    unfold flipped
    rw [embed]
    unfold value W
    simp [Fin.sum_univ_succ,haf,reversed]
    ring_nf
    nlinarith [show t^4=(1/18:ℝ)^2 by rw [show (4:ℕ) = 2*2 by rfl, pow_mul,s]]
  obtain ⟨⟨n,d,_⟩,v⟩ := model t s
  refine ⟨by rw [m]; exact ⟨n,d⟩, val, ?_⟩
  have id := phase_identity (flipped t)
  rw [m] at id
  unfold cv at val
  unfold value at v
  linarith

theorem best_1080 (k : ℝ) :
    (∀ z : CPair, Feasible (mag z) →
      ∑ i, loss ‖z i‖ + k * penalty z ≤ 9720 * (89/972 - cv z)) ↔ k ≤ 1080 := by
  constructor
  · intro h
    let t := Real.sqrt (1/18)
    obtain ⟨f,v,p⟩ := flip_witness t (Real.sq_sqrt (by norm_num)) (Real.sqrt_nonneg _)
    have l := h _ f
    rw [v,p] at l
    have nonneg : 0 ≤ ∑ i, loss ‖flipped t i‖ :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  · intro l z h
    have p : 0 ≤ penalty z := Finset.sum_nonneg fun i _ => err_nonneg z i
    exact (add_le_add_left (mul_le_mul_of_nonneg_right l p) _).trans (enhanced_gap z h)
end PairBox.Free
