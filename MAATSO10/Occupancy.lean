import MAATSO10.Triple

/-! Count occupations in the eigenframe. The four triple masses count
components with exactly three internal indices once, and the central one four times. -/
noncomputable section
namespace MAAT.Cone
open Fock
open scoped Matrix
set_option maxHeartbeats 1500000

def mask (i : Axis) (f : Space) : Space := fun s => if i ∈ s then f s else 0

lemma mask_one (i : Axis) (f : Space) : put i (take i f) = mask i f := by
  funext s
  exact put_take_at i f s

lemma mask_move {i j : Axis} (h : i ≠ j) (f : Space) :
    put i (mask j f) = mask j (put i f) := by
  funext s
  by_cases hj : j ∈ s <;> simp [mask,put_at,h.symm,hj]

lemma one_mass (Y : Four) (i : Axis) :
    T Y i i = br (mask i (amp0 Y)) (amp0 Y) := by
  rw [← amp_slice,← amp0_down,en,adj,mask_one]

lemma three_mass (Y : Four) {i j k : Axis} (h : i ≠ j) (l : i ≠ k) (m : j ≠ k) :
    en (amp3 Y i j k) = br (mask k (mask j (mask i (amp0 Y)))) (amp0 Y) := by
  rw [← amp2_down,← amp1_down,← amp0_down,en,adj,br_flip,adj,br_flip,adj,
    mask_one,mask_move m,mask_one,mask_move l,mask_move h,mask_one]

lemma four_mass (Y : Four) :
    (Y first)^2 = br (mask 3 (mask 2 (mask 1 (mask 0 (amp0 Y))))) (amp0 Y) := by
  have hh : (Y first)^2 = en (amp4 Y 0 1 2 3) := by
    rw [amp4,en,br_empty,e,show sgn4 0 1 2 3 = 1 by decide,Int.cast_one,one_mul,pick,
      dif_pos (show ({0,1,2,3} : Finset Axis).card = 4 by decide),pow_two]
    rfl
  rw [hh,← amp3_down,← amp2_down,← amp1_down,← amp0_down,en,
    adj,br_flip,adj,br_flip,adj,br_flip,adj,mask_one,
    mask_move (by decide : (2:Axis) ≠ 3),mask_one,
    mask_move (by decide : (1:Axis) ≠ 3),mask_move (by decide : (1:Axis) ≠ 2),mask_one,
    mask_move (by decide : (0:Axis) ≠ 3),mask_move (by decide : (0:Axis) ≠ 2),
    mask_move (by decide : (0:Axis) ≠ 1),mask_one]

def tripleSum (Y : Four) :=
  en (amp3 Y 0 1 2) + en (amp3 Y 0 1 3) + en (amp3 Y 0 3 2) + en (amp3 Y 3 1 2)

lemma four_inside (Y : Four) :
    interior Y = T Y 0 0 + T Y 1 1 + T Y 2 2 + T Y 3 3 := by
  unfold interior
  rw [show (Finset.univ : Finset Axis) = {0,1,2,3,4,5,6,7,8,9} by decide]
  simp [tag,inside,Finset.sum_insert]
  ring

theorem count_tail (Y : Four) :
    interior Y + 2*(Y first)^2 ≤ 2*N Y + tripleSum Y := by
  rw [four_inside,one_mass,one_mass,one_mass,one_mass,four_mass,
    ← amp_norm,tripleSum,three_mass Y (i:=0) (j:=1) (k:=2) (by decide) (by decide) (by decide),
    three_mass Y (i:=0) (j:=1) (k:=3) (by decide) (by decide) (by decide),
    three_mass Y (i:=0) (j:=3) (k:=2) (by decide) (by decide) (by decide),
    three_mass Y (i:=3) (j:=1) (k:=2) (by decide) (by decide) (by decide)]
  simp only [en,br,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  by_cases h0 : (0:Axis) ∈ s <;> by_cases h1 : (1:Axis) ∈ s <;>
    by_cases h2 : (2:Axis) ∈ s <;> by_cases h3 : (3:Axis) ∈ s <;>
    simp [mask,h0,h1,h2,h3] <;> linarith only [sq_nonneg (amp0 Y s)]

theorem triple_sum_max {X : Four} (h : Nearest 1 X (X₀ 1)) {g : Rotation}
    (hg : g*gᵀ = 1) : tripleSum (changeAxes g X) ≤ 4*(X first)^2 := by
  have a := triple_bound h hg (Equiv.refl _)
  have b := triple_bound h hg (Equiv.swap 2 3)
  have c := triple_bound h hg (Equiv.swap 1 3)
  have d := triple_bound h hg (Equiv.swap 0 3)
  simp [Equiv.swap_apply_def] at a b c d
  unfold tripleSum
  linarith only [a,b,c,d]

end MAAT.Cone
