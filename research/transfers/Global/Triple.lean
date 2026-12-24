import Global.Commute
import Global.Compress
import Global.Eliminate

/- Deleting one of the least occupied axes. A complex reflection inside
   the two remaining axes cancels its sole unwanted complementary entry. -/
noncomputable section
namespace CPair
open Fock16 Purity16 Finset
set_option maxHeartbeats 3200000

def Diagonal (x : Space) :=
  ∀ i j : Orb, i ≠ j → gamma (tensor x) 1 (fun _ => i) (fun _ => j) = 0

theorem after_base (x : Space) (hx : grade 4 x) (i j : Orb) (h : ℝ) (hh : -1 ≤ h) :
    DoubleStep.Base (‖x‖^2+h*occ x i) ((1+h)*wt (coeff x)-h*remW x i)
      ((1+h)*occ x j - h*occ (dil x i 0) j) := by
  obtain ⟨g,n,w,t⟩ := after_all x hx i h hh
  rw [←n,←w,←t]
  exact base _ g _

theorem tail3 (x : Space) (hx : grade 4 x) (n : ‖x‖^2=1)
    (diag : Diagonal x) (o : Antitone (occ x)) :
    DoubleStep.Tail3 (wt (coeff x)) (occ x 9) (occ x 7) := by
  have c : Compressed x {7,8} (occ x 7) :=
    compressed_init x hx diag (by intro i hi; apply o; revert i; decide)
  obtain ⟨u,hu,s,z⟩ := flip_zero x 9 7 8 (by decide) (by decide) (by decide)
  have f : u 9=0 := s 9 (by decide) (by decide)
  have v := compressed_flip c hu (fun i h => s i
    (by rintro rfl; simp at h) (by rintro rfl; simp at h))
  have b := residual _ _ _ (by decide) z
  have h := after_base _ (flip_grade u hx) 9 7 2.2 (by norm_num)
  rw [flip_norm _ hu,n,keep_occ x _ u hu f] at b h
  rw [flip_energy _ hu,show (1:ℝ)+2.2=3.2 by norm_num] at h
  exact ⟨_,_,_,compressed_axis v (by decide : (7:Orb) ∈ ({7,8}:Finset Orb)),b,h⟩

theorem generic_cap (x : Space) (hx : grade 4 x) :
    wt (coeff x) ≤ 9/5*(‖x‖^2)^2 := by
  have g := diag_sharp hx
  have q := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset Orb)
    (fun _ => (1:ℝ)) (fun i => occ x i)
  simp [occ,trace_take x hx,Orb] at q
  unfold D occ at g
  linarith only [g,q]

theorem triple (x : Space) (hx : grade 4 x) (u : ℝ)
    (a : occ x 5 ≤ u) (b : occ x 6 ≤ u) (h : u ≤ ‖x‖^2/2)
    (z : coeff x 5 6 = 0) :
    DoubleStep.Triple (‖x‖^2) (wt (coeff x)) u := by
  have g := after_base x hx 5 6 0.6 (by norm_num)
  rw [show (1:ℝ)+0.6=1.6 by norm_num] at g
  have l : 0 ≤ occ x 5 := sq_nonneg _
  exact ⟨l.trans a,h,generic_cap x hx,_,_,_,_,l,a,b,residual x 5 6 (by decide) z,g⟩

#print axioms tail3
#print axioms triple
end CPair
