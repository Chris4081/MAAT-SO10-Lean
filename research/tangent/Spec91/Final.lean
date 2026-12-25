import Spec91.Strong
import Spec91.LowerCert
import Spec91.Mix0
import Spec91.Mix1
import New91.Top5

/-! Spectral alternatives at W ≥ 11/9. In the lower-L branch the
top pair must compensate for the deficit in the top four. -/
noncomputable section
namespace Spec91
open Fock16 Purity16 Finset CPair SharedR Range91
set_option maxHeartbeats 9200000

theorem alternatives (x : Space) (hx : grade 4 x) (unit : ‖x‖^2=1)
    (o : Antitone (occ x)) (tr : ∑ i, occ x i = 4) (s : ∑ i, occ x i^2 = 56/27)
    (diag : Diagonal x) (hw : 11/9 ≤ wt (coeff x)) :
    2.552 ≤ FourCut.occupation x ∧
    (FourCut.occupation x ≤ 2.586 →
      3.484 ≤ FourCut.occupation x + 0.65*(occ x 0+occ x 1)) := by
  have jf := floor91 x hx unit tr s 9 hw
  have five := New91.five91 x hx unit hw
  obtain ⟨am,jm⟩ := A.extremes _ _ _ hw (high061 x hx unit tr s 0) (low x hx unit tr s 9)
  have tm := A.three _ _ _ _ hw am (o (show (0:Orb) ≤ 1 by decide))
    (o (show (1:Orb) ≤ 2 by decide)) (balanced_top3 x hx unit)
  obtain ⟨n,p,nt,nn,c⟩ := last_pair x hx unit o diag
  have v0 := A.cut0 _ _ _ _ hw nn c
  have v1 := A.cut1 _ _ _ _ hw nn c
  have v2 := A.cut2 _ _ _ _ hw nn c
  have v3 := A.cut3 _ _ _ _ hw nn c
  have v4 := A.cut4 _ _ _ _ hw nn c
  have v5 := A.cut5 _ _ _ _ hw nn c
  have floor : wt (coeff x) - remW x 9 ≤ 6*occ x 9*(1-occ x 9) := by
    have q := incident x hx 9
    rw [unit] at q
    unfold remW
    linarith only [q]
  have th : 2439/6250 < occ x 7 + 57/50*occ x 9 := by linarith only [v1,nt]
  have tf : 0.73463 < occ x 5+1.2*occ x 7+1.6*occ x 9 := by
    by_contra! bad
    exact (not_lt.mpr bad) (A.nested_cut _ _ _ _ _ hw jm
      (o (show (7:Orb) ≤ 9 by decide)) (o (show (5:Orb) ≤ 7 by decide))
      floor (A.nested91 x hx unit diag o hw th bad))
  have pre := leading x hx unit o tr s diag (by linarith only [hw])
  rw [ten] at tr s
  simp only [FourCut.occupation,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero] at pre ⊢
  simp only [←add_assoc] at pre ⊢
  change 2.47 ≤ occ x 0+occ x 1+occ x 2+occ x 3 at pre
  have h0 := sub_nonneg.mpr (o (show (0:Orb) ≤ 1 by decide))
  have h1 := sub_nonneg.mpr (o (show (1:Orb) ≤ 2 by decide))
  have h2 := sub_nonneg.mpr (o (show (2:Orb) ≤ 3 by decide))
  have h3 := sub_nonneg.mpr (o (show (3:Orb) ≤ 4 by decide))
  have h4 := sub_nonneg.mpr (o (show (4:Orb) ≤ 5 by decide))
  have h5 := sub_nonneg.mpr (o (show (5:Orb) ≤ 6 by decide))
  have h6 := sub_nonneg.mpr (o (show (6:Orb) ≤ 7 by decide))
  have h7 := sub_nonneg.mpr (o (show (7:Orb) ≤ 8 by decide))
  have h8 := sub_nonneg.mpr (o (show (8:Orb) ≤ 9 by decide))
  have h9 : 0 ≤ 72897/100000 - occ x 0 := by linarith only [am]
  have h10 : 0 ≤ -occ x 0 - occ x 1 - occ x 2 + 50853/25000 := by linarith only [tm]
  have h12 : 0 ≤ occ x 7 + occ x 9 - 3659/10000 := by linarith only [v0,nt]
  have h14 : 0 ≤ occ x 7 + 13*occ x 9/10 - 10383/25000 := by linarith only [v2,nt]
  have h15 : 0 ≤ occ x 7 + 8*occ x 9/5 - 22819/50000 := by linarith only [v3,nt]
  have h16 : 0 ≤ occ x 7 + 19*occ x 9/10 - 2459/5000 := by linarith only [v4,nt]
  have h17 : 0 ≤ occ x 7 + 21*occ x 9/10 - 25657/50000 := by linarith only [v5,nt]
  have h18 : 0 ≤ occ x 5 + 6*occ x 7/5 + 8*occ x 9/5 - 73463/100000 := by linarith only [tf]
  have j0 : occ x 9 ≤ 0.255 := by linarith only [tr,pre,h4,h5,h6,h7,h8]
  have t0 : occ x 7 ≤ 0.347 := by linarith only [tr,pre,h4,h5,h6,h8,jm]
  have f0 : occ x 5 ≤ 0.400 := by linarith only [tr,pre,h4,h6,h8,h12]
  have a := nested_pair x hx unit o diag
  have q2 := sub_nonneg.mpr (hw.trans (nested2 _ _ _ _ (sq_nonneg _) j0 t0 f0 a))
  have q1 := sub_nonneg.mpr (hw.trans (nested1 _ _ _ _ (sq_nonneg _) j0 t0 f0 a))
  have h19 : 0 ≤ -occ x 0 - occ x 1 - occ x 2 - occ x 3 - occ x 4 + 2923051/1000000 := by
    linarith only [five]
  have h20 : 0 ≤ occ x 9 - 9889/100000 := by linarith only [jf]
  change 2.552 ≤ occ x 0+occ x 1+occ x 2+occ x 3 ∧
    (occ x 0+occ x 1+occ x 2+occ x 3 ≤ 2.586 →
      3.484 ≤ occ x 0+occ x 1+occ x 2+occ x 3 + 0.65*(occ x 0+occ x 1))
  constructor
  · by_contra! bad
    have h11 : 0 ≤ -occ x 0 - occ x 1 - occ x 2 - occ x 3 + 319/125 := by linarith only [bad]
    apply (not_lt.mpr s.ge)
    exact LowerCert _ _ _ _ _ _ _ _ _ _ tr h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
      h14 h15 h16 h17 h18 h19 h20 (by linarith only [j0]) q2
  intro small
  by_contra! bad
  have h11 : 0 ≤ -occ x 0 - occ x 1 - occ x 2 - occ x 3 + 1293/500 := by linarith only [small]
  have h22 : 0 ≤ -33*occ x 0/20 - 33*occ x 1/20 - occ x 2 - occ x 3 + 871/250 := by
    linarith only [bad]
  apply (not_lt.mpr s.ge)
  rcases le_total (occ x 9) (11/100) with l | l
  · exact Mix0 _ _ _ _ _ _ _ _ _ _ tr h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
      h14 h16 h17 h19 h20 (sub_nonneg.mpr l) h22 q2
  · exact Mix1 _ _ _ _ _ _ _ _ _ _ tr h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
      h12 h14 h15 h16 h19 (sub_nonneg.mpr l) (by linarith only [j0]) h22 q1

theorem lower (x : Space) (hx : grade 4 x) (unit : ‖x‖^2=1)
    (o : Antitone (occ x)) (tr : ∑ i, occ x i = 4) (s : ∑ i, occ x i^2 = 56/27)
    (diag : Diagonal x) (hw : 11/9 ≤ wt (coeff x)) : 2.552 ≤ FourCut.occupation x :=
  (alternatives x hx unit o tr s diag hw).1

theorem mixed (x : Space) (hx : grade 4 x) (unit : ‖x‖^2=1)
    (o : Antitone (occ x)) (tr : ∑ i, occ x i = 4) (s : ∑ i, occ x i^2 = 56/27)
    (diag : Diagonal x) (hw : 11/9 ≤ wt (coeff x)) (hL : FourCut.occupation x ≤ 2.586) :
    3.484 ≤ FourCut.occupation x + 0.65*(occ x 0+occ x 1) :=
  (alternatives x hx unit o tr s diag hw).2 hL

#print axioms alternatives
#print axioms lower
#print axioms mixed
end Spec91
