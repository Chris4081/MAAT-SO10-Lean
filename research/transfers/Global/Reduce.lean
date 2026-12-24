import Global.Upper
import Global.Five
import Global.Cuts

/- The tail bound is invoked only on the potentially violating half-space.
   The final scalar certificate is the unchanged one from the addendum. -/
noncomputable section
namespace CPair
open Fock16 Purity16 Paper16 Finset
set_option maxHeartbeats 4800000

theorem upper_only (x : Space) (hx : grade 4 x) (unit : ‖x‖^2=1)
    (o : Antitone (occ x)) (tr : ∑ i, occ x i = 4) (s : ∑ i, occ x i^2 = 56/27)
    (diag : Diagonal x) (hh : DoubleStep.High (wt (coeff x)) (occ x 0)) :
    wt (coeff x) < 32/25 := by
  by_contra! h
  obtain ⟨am,jm⟩ := DoubleStep.extremes _ _ _ h hh (low x hx unit tr s 9)
  have th := DoubleStep.tail3 _ (occ x 9) _ h (sq_nonneg _) (o (show (7:Orb) ≤ 9 by decide))
    (tail3 x hx unit diag o)
  have tf : 0.3358 < occ x 5+0.65*occ x 9 := by
    by_contra! r
    exact (not_lt.mpr h) (restricted_cap x hx unit o tr s hh
      (tail3 x hx unit diag o) (tail5 x hx unit diag o h r))
  have tm := DoubleStep.three _ _ _ _ h am (o (show (0:Orb) ≤ 1 by decide))
    (o (show (1:Orb) ≤ 2 by decide)) (top3 x hx unit)
  rw [ten] at tr s
  apply not_lt.mpr h
  apply leading_cut x hx unit o am
  by_contra! bad
  have v := DoubleStep.spectrum _ _ _ _ _ _ _ _ _ _ tr
    (sub_nonneg.mpr (o (by decide))) (sub_nonneg.mpr (o (by decide)))
    (sub_nonneg.mpr (o (by decide))) (sub_nonneg.mpr (o (by decide)))
    (sub_nonneg.mpr (o (by decide))) (sub_nonneg.mpr (o (by decide)))
    (sub_nonneg.mpr (o (by decide))) (sub_nonneg.mpr (o (by decide)))
    (sub_nonneg.mpr (o (by decide))) (by linarith only [am]) (by linarith only [jm])
    (by linarith only [bad]) (by linarith only [tm]) (by linarith only [th])
    (by linarith only [tf])
  linarith only [v,s]

#print axioms upper_only
end CPair
