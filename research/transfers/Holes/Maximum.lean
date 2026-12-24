import Holes.Domain
/-! An explicit, attained boundary for every particle count through nine orbitals. -/
noncomputable section
namespace ParticleHole

def boundary (d n : ℕ) (p : ℝ) : ℝ :=
  if min n (d-n) ≤ 3 then
    (count2 n - ((n:ℝ)-2)*(n - (n:ℝ)^2*p))/(count2 n)^2
  else if n=5 then F5 p else if d=9 then F9 p else 2/3*p

theorem attained {n d : ℕ} (hn : 2 ≤ n) (h : n ≤ d) (hd : d ≤ 9)
    (p : ℝ) (hp : (fibre (Fin d) n p).Nonempty) :
    IsGreatest (fibre (Fin d) n p) (boundary d n p) := by
  unfold boundary
  split
  · rename_i k
    have e : Fintype.card (Fin d) = n + (d-n) := by rw [Fintype.card_fin];omega
    rw [singleton e hn k hp]
    exact ⟨rfl,fun _ hq => le_of_eq (Set.mem_singleton_iff.mp hq)⟩
  rcases (by omega : (n=4 ∧ d=8) ∨ (n=4 ∧ d=9) ∨ (n=5 ∧ d=9)) with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [if_neg (by decide : (4:ℕ)≠5),if_neg (by decide : (8:ℕ)≠9)]
    exact sharp8 p ((domain8 p).mp hp).1 ((domain8 p).mp hp).2
  · rw [if_neg (by decide : (4:ℕ)≠5),if_pos rfl]
    exact sharp9 p ((domain9 p).mp hp).1 ((domain9 p).mp hp).2
  · rw [if_pos rfl]
    exact sharp5 p ((domain5 p).mp hp).1 ((domain5 p).mp hp).2

/-- This tests feasibility and gives the attained maximum at once. The set
    ranges over the full complex Fock sector with the indicated purities. -/
theorem maximum {n d : ℕ} (hn : 2 ≤ n) (h : n ≤ d) (hd : d ≤ 9) (p q : ℝ) :
    IsGreatest (fibre (Fin d) n p) q ↔
      (n:ℝ)-n^2*p ∈ Set.Icc (0:ℝ) (cap d (min n (d-n))) ∧ q = boundary d n p := by
  rw [← domain_all hn h hd]
  constructor
  · intro greatest
    have hp : (fibre (Fin d) n p).Nonempty := ⟨q,greatest.1⟩
    exact ⟨hp,greatest.unique (attained hn h hd p hp)⟩
  · rintro ⟨hp,rfl⟩
    exact attained hn h hd p hp

#print axioms attained
#print axioms maximum
end ParticleHole
