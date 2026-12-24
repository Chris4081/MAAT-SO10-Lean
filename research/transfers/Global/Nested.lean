import Global.NestedRows
import Global.ScalarTail

/-! A shared deletion witness for the two nested projections. The same
reflected state supplies the residual before and after the first scaling. -/
noncomputable section
namespace CPair
open Fock16 Purity16 Finset
set_option maxHeartbeats 4400000

theorem nested (x : Space) (hx : grade 4 x) (n : ‖x‖^2=1)
    (diag : Diagonal x) (o : Antitone (occ x))
    (big : 251/200 ≤ wt (coeff x))
    (th : 1977/5000 < occ x 7+57/50*occ x 9)
    (bad : occ x 5+1.2*occ x 7+1.6*occ x 9 ≤ 0.76875) :
    SharedR.Nested (wt (coeff x)) (occ x 9) (occ x 7) (occ x 5) (remW x 9) := by
  obtain ⟨a,ha,a7,rem,z7,z5,z⟩ := nested_rows x hx n diag o
  have a5 := compressed_axis ha.space (by decide : (5:Orb) ∈ bottom)
  let d := dil a 9 0
  let m := min (occ d 7) (occ d 5)
  let b := after a 9 1.44
  have r7 := residual _ _ _ (by decide) z7
  have r5 := residual _ _ _ (by decide) z5
  rw [ha.unit,ha.last,rem] at r7 r5
  have r : remW x 9 ≤ 4*m*(1-occ x 9-m) := by
    rcases le_total (occ d 7) (occ d 5) with h|h
    · rw [show m = occ d 7 from min_eq_left h];exact r7
    rw [show m = occ d 5 from min_eq_right h];exact r5
  obtain ⟨gb,nb,wb,q⟩ := after_all a ha.grade4 9 1.44 (by norm_num)
  rw [ha.unit,ha.last] at nb
  rw [ha.energy,rem,show (1:ℝ)+1.44=2.44 by norm_num] at wb
  have s (i : Orb) : occ b i = 2.44*occ a i - 1.44*occ d i := by
    simpa only [show (1:ℝ)+1.44=2.44 by norm_num] using q i
  let adj (i : Orb) := (occ b i + 1.44*m)/2.44
  have reduce (i : Orb) : 2.44*adj i - 1.44*m = occ b i := by unfold adj;ring
  have le (i : Orb) (hi : m ≤ occ d i) : adj i ≤ occ a i := by
    linarith only [s i,reduce i,hi]
  refine ⟨adj 7,adj 5,m,(le 7 (min_le_left _ _)).trans a7,
    (le 5 (min_le_right _ _)).trans a5,r,?_⟩
  rw [reduce,reduce,←nb,←wb]
  have nextStep := after_base b gb 7 5 1.07 (by norm_num)
  rw [show (1:ℝ)+1.07=2.07 by norm_num] at nextStep
  refine ⟨sq_nonneg _,?_,_,_,residual _ _ _ (by decide) z,nextStep⟩
  have floor := incident x hx 9
  rw [n] at floor
  have pos : 0 ≤ occ x 9 := sq_nonneg _
  have xd : 0 ≤ occ d 5 := sq_nonneg _
  have quarter : remW x 9 ≤ 4 * occ d 5 := by
    change remW x 9 ≤ 4 * occ d 5 * (1-occ x 9-occ d 5) at r5
    linarith only [r5,mul_nonneg pos xd,sq_nonneg (occ d 5)]
  unfold remW at quarter
  change 2*occ b 5 ≤ ‖b‖^2
  change ‖b‖^2 = _ at nb
  have ub : occ x 9 ≤ 1 := by linarith only [putnorm x 9,n,sq_nonneg ‖put 9 x‖]
  linarith only [s 5,nb,a5,bad,th,floor,big,quarter,ub,sq_nonneg (occ x 9-0.2)]

#print axioms nested
end CPair
