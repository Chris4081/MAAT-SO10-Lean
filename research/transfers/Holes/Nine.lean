import Holes.Wedge
/-! Final, unconditional upper bounds in the subset-coordinate model. -/
noncomputable section
namespace ParticleHole
open Fock16
variable {ι : Type} [LinearOrder ι] [Fintype ι]

theorem compatibility (x : H ι) (hx : grade 4 x) (hu : ‖x‖^2=1)
    (d : Fintype.card ι = 8 ∨ Fintype.card ι = 9) : Compatible x := by
  rcases d with d|d
  · exact compatible8 x hx hu d
  · exact compatible9 x hx hu d

theorem all_sectors {n : ℕ} (x : H ι) (hx : grade n x) (hu : ‖x‖^2=1)
    (d : Fintype.card ι ≤ 9) (hn : 2 ≤ n) (hn' : n ≤ Fintype.card ι) :
    let k := min n (Fintype.card ι-n)
    let D := (n:ℝ) - (n:ℝ)^2*purity1 n x
    purity2 n x ≤ (count2 n - ((n:ℝ)-2)*D +
      (if k ≤ 3 then 0 else upper (Fintype.card ι) D)) / count2 n ^2 := by
  dsimp only
  rw [← delta_purity x (show 0<n by omega)]
  apply through_nine_upper _ hx hu (by omega) d
  intro k y oy hy
  apply compatibility _ hy _ (by omega)
  rcases oy with rfl|rfl
  · exact hu
  · exact dual_unit x hu

theorem eight_nine_84 (x : H ι) (hx : grade 4 x) (hu : ‖x‖^2 = 1)
    (d : Fintype.card ι = 8 ∨ Fintype.card ι = 9) (p : purity1 4 x = 7/54) :
    purity2 4 x ≤ 84/972 :=
  at_seven_over_54 _ hx hu d p (compatibility _ hx hu d)

#print axioms all_sectors
#print axioms eight_nine_84
end ParticleHole
