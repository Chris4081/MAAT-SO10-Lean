import FermionGeometry.Blocks16
noncomputable section
namespace Blocks16
open Fock16 Slices16 DeletionFock16
set_option maxHeartbeats 4700000

theorem scalar_row (v : O) (hv : grade 0 v) :
    ‖v‖^2 = ‖v ∅‖^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_eq_single_of_mem ∅ (Finset.mem_univ _) ?_
  intro s _ h
  rw [hv s (by simpa using h)]
  simp

theorem vector_row (v : O) (hv : grade 1 v) :
    ‖v‖^2 = ∑ i : Fin 6, ‖v {i}‖^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  have sub : (Finset.univ.filter fun s : Finset (Fin 6) => s.card=1)
      = Finset.univ.image (fun i : Fin 6 => ({i} : Finset (Fin 6))) := by
    ext s
    simp [Finset.card_eq_one]
    simp [eq_comm]
  have keep : ∑ s, ‖v s‖^2 =
      ∑ s with s.card=1, ‖v s‖^2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h : s.card = 1
    · simp [h]
    · simp [h,hv s h]
  rw [keep,sub,Finset.sum_image]
  intro i _ j _ eq
  simpa using eq

theorem mass_amp {X : Slices16.Field} (hx : grade 4 X) :
    mass first X 0 = ‖row X Finset.univ ∅‖^2 := by
  rw [mass_A]
  apply scalar_row
  simpa using grade_row hx Finset.univ

theorem mass_bvec {X : Slices16.Field} (hx : grade 4 X) :
    mass first X 1 = ∑ i : Fin 4,
      ‖(WithLp.toLp 2 (fun j : Fin 6 => (-1:ℂ)^i.val * row X {i}ᶜ {j}) : V (Fin 6))‖^2 := by
  rw [mass_B]
  apply Finset.sum_congr rfl
  intro i _
  have g : grade 1 (row X {i}ᶜ) := by simpa [Finset.card_compl] using grade_row hx {i}ᶜ
  rw [vector_row _ g,EuclideanSpace.norm_sq_eq]
  simp

end Blocks16
