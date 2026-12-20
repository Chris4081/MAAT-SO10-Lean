import FreeL.Quantitative
import FreeL.Complex
noncomputable section
namespace PairBox.Free

def boundaryMasks : Finset (Fin 10 → Bool) :=
  Finset.univ.erase (fun _ => true)

theorem mask_count : boundaryMasks.card = 1023 := by
  rw [boundaryMasks, Finset.card_erase_of_mem (Finset.mem_univ _)]
  simp

theorem exclude_1023 (x : PairAmp) (h : Feasible x) (m : Fin 10 → Bool) (b : m ∈ boundaryMasks)
    (support : ∀ i, m i = true ↔ x i ≠ 0) : value x ≤ 889/9720 := by
  have n := (Finset.mem_erase.mp b).1
  have z : ∃ i, x i = 0 := by
    by_contra! hne
    exact n (funext fun i => (support i).mpr (hne i))
  obtain ⟨i,hi⟩ := z
  have one : 1 ≤ (Finset.univ.filter (fun j => x j = 0)).card :=
    Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  have c : (1:ℝ) ≤ ((Finset.univ.filter (fun j => x j = 0)).card:ℝ) := by exact_mod_cast one
  linarith only [c,boundary_gap x h]

theorem complex_gap (x : CPair) (h : Feasible (mag x)) :
    ∑ i, loss ‖x i‖ ≤ 9720 * (89/972 - cv x) := by
  have z := gap (mag x) h
  have d : cv x ≤ value (mag x) := by
    unfold cv value
    linarith [dominate x]
  exact le_trans z (by linarith)
end PairBox.Free
