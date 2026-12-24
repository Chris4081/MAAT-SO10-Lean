import Holes.Rank
/-! Exact domain of the smaller sectors, including odd rank loss. -/
noncomputable section
namespace ParticleHole.Low
open Fock16
set_option maxHeartbeats 4500000
variable {d n m : ℕ}

theorem domain2 (lo : 4 ≤ d) (hi : d ≤ 9) (p : ℝ) :
    (fibre (Fin d) 2 p).Nonempty ↔ p ∈ Set.Icc (1/(↑(2*(d/2):ℕ):ℝ)) (1/2) := by
  constructor
  · rintro ⟨_,x,hx,hu,rfl,_⟩
    obtain ⟨low,high⟩ := purity_bounds x hx hu (by decide)
      (by rw [Fintype.card_fin];omega)
    rw [Fintype.card_fin] at low
    norm_num only [Nat.cast_ofNat] at high
    refine ⟨?_,high⟩
    by_cases q : d%2=0
    · rwa [show 2*(d/2)=d by omega]
    have a := odd_two x hx hu (by rw [Fintype.card_fin]; exact ⟨d/2, by omega⟩)
       (by rw [Fintype.card_fin];omega)
    rw [Fintype.card_fin] at a
    rwa [show 2*(d/2)=d-1 by omega,Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one]
  intro h
  interval_cases d
  · let R : Fin 2 → Finset (Fin 4) := ![{0,1},{2,3}]
    have g : Balanced 2 4 R := by unfold R; constructor <;> decide
    exact fill R 0 g (by decide) (by decide) p h.1 h.2
  · let R : Fin 2 → Finset (Fin 5) := ![{0,1},{2,3}]
    have g : Balanced 2 4 R := by unfold R; constructor <;> decide
    exact fill R 0 g (by decide) (by decide) p h.1 h.2
  · let R : Fin 3 → Finset (Fin 6) := ![{0,1},{2,3},{4,5}]
    have g : Balanced 2 6 R := by unfold R; constructor <;> decide
    exact fill R 0 g (by decide) (by decide) p h.1 h.2
  · let R : Fin 3 → Finset (Fin 7) := ![{0,1},{2,3},{4,5}]
    have g : Balanced 2 6 R := by unfold R; constructor <;> decide
    exact fill R 0 g (by decide) (by decide) p h.1 h.2
  · let R : Fin 4 → Finset (Fin 8) := ![{0,1},{2,3},{4,5},{6,7}]
    have g : Balanced 2 8 R := by unfold R; constructor <;> decide
    exact fill R 0 g (by decide) (by decide) p h.1 h.2
  · let R : Fin 4 → Finset (Fin 9) := ![{0,1},{2,3},{4,5},{6,7}]
    have g : Balanced 2 8 R := by unfold R; constructor <;> decide
    exact fill R 0 g (by decide) (by decide) p h.1 h.2
theorem domain3 (lo : 6 ≤ d) (hi : d ≤ 9) (p : ℝ) :
    (fibre (Fin d) 3 p).Nonempty ↔ p ∈ Set.Icc (1/(d:ℝ)) (1/3) := by
  constructor
  · rintro ⟨_,x,hx,hu,rfl,_⟩
    obtain ⟨low,high⟩ := purity_bounds x hx hu (by decide)
      (by rw [Fintype.card_fin];omega)
    rw [Fintype.card_fin] at low
    norm_num only [Nat.cast_ofNat] at high
    exact ⟨low,high⟩
  intro h
  interval_cases d
  · let R : Fin 2 → Finset (Fin 6) := ![{0,1,2},{3,4,5}]
    have g : Balanced 3 6 R := by unfold R; constructor <;> decide
    exact fill R 0 g (by decide) (by decide) p h.1 h.2
  · let R : Fin 7 → Finset (Fin 7) := ![{0,1,3},{1,2,4},{2,3,5},{3,4,6},{4,5,0},{5,6,1},{6,0,2}]
    have g : Balanced 3 7 R := by unfold R; constructor <;> decide
    exact fill R 0 g (by decide) (by decide) p h.1 h.2
  · let R : Fin 8 → Finset (Fin 8) := ![{0,1,3},{1,2,4},{2,3,5},{3,4,6},{4,5,7},{5,6,0},{6,7,1},{7,0,2}]
    have g : Balanced 3 8 R := by unfold R; constructor <;> decide
    exact fill R 0 g (by decide) (by decide) p h.1 h.2
  · let R : Fin 9 → Finset (Fin 9) := ![{0,1,3},{1,2,4},{2,3,5},{3,4,6},{4,5,7},{5,6,8},{6,7,0},{7,8,1},{8,0,2}]
    have g : Balanced 3 9 R := by unfold R; constructor <;> decide
    exact fill R 0 g (by decide) (by decide) p h.1 h.2

#print axioms domain2
#print axioms domain3
end ParticleHole.Low
