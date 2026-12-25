import Spec91.CutsA
import Spec91.CutsB
import Spec91.Pre0
import Spec91.First0
import Spec91.First1
import Spec91.First2
import Spec91.Second0
import Spec91.Second1
import Spec91.Second2

/-! Common spectral estimates on the actual four-form. The first
threshold locates any potential counterexample to 91. The second
threshold suffices for the unrestricted bound 91.4. -/
noncomputable section
namespace Spec91
open Fock16 Purity16 Finset CPair SharedR Range91
set_option maxHeartbeats 9200000

theorem leading (x : Space) (hx : grade 4 x) (unit : ‖x‖^2=1)
    (o : Antitone (occ x)) (tr : ∑ i, occ x i = 4) (s : ∑ i, occ x i^2 = 56/27)
    (diag : Diagonal x) (hw : 11/9 ≤ wt (coeff x)) : 2.47 ≤ FourCut.occupation x := by
  obtain ⟨am,jm⟩ := A.extremes _ _ _ hw (high061 x hx unit tr s 0) (low x hx unit tr s 9)
  have tm := A.three _ _ _ _ hw am (o (show (0:Orb) ≤ 1 by decide))
    (o (show (1:Orb) ≤ 2 by decide)) (balanced_top3 x hx unit)
  obtain ⟨n,p,nt,nn,c⟩ := last_pair x hx unit o diag
  have v0 := A.cut0 _ _ _ _ hw nn c
  have v1 := A.cut1 _ _ _ _ hw nn c
  have v5 := A.cut5 _ _ _ _ hw nn c
  rw [ten] at tr s
  simp only [FourCut.occupation,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  rw [←add_assoc,←add_assoc]
  change 2.47 ≤ occ x 0+occ x 1+occ x 2+occ x 3
  by_contra! bad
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
  have h11 : 0 ≤ -occ x 0 - occ x 1 - occ x 2 - occ x 3 + 247/100 := by linarith only [bad]
  have h12 : 0 ≤ occ x 7 + occ x 9 - 3659/10000 := by linarith only [v0,nt]
  have h13 : 0 ≤ occ x 7 + 57*occ x 9/50 - 2439/6250 := by linarith only [v1,nt]
  have h17 : 0 ≤ occ x 7 + 21*occ x 9/10 - 25657/50000 := by linarith only [v5,nt]
  have h18 : 0 ≤ occ x 9 - 1793/25000 := by linarith only [jm]
  apply (not_lt.mpr s.ge)
  exact Pre0 _ _ _ _ _ _ _ _ _ _ tr h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h17 h18

#print axioms leading

theorem target (x : Space) (hx : grade 4 x) (unit : ‖x‖^2=1)
    (o : Antitone (occ x)) (tr : ∑ i, occ x i = 4) (s : ∑ i, occ x i^2 = 56/27)
    (diag : Diagonal x) (hw : 11/9 ≤ wt (coeff x)) : 2.495 ≤ FourCut.occupation x := by
  obtain ⟨am,jm⟩ := A.extremes _ _ _ hw (high061 x hx unit tr s 0) (low x hx unit tr s 9)
  have tm := A.three _ _ _ _ hw am (o (show (0:Orb) ≤ 1 by decide))
    (o (show (1:Orb) ≤ 2 by decide)) (balanced_top3 x hx unit)
  obtain ⟨n,p,nt,nn,c⟩ := last_pair x hx unit o diag
  have v0 := A.cut0 _ _ _ _ hw nn c
  have v1 := A.cut1 _ _ _ _ hw nn c
  have v2 := A.cut2 _ _ _ _ hw nn c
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
  rw [←add_assoc,←add_assoc] at pre ⊢
  change 2.47 ≤ occ x 0+occ x 1+occ x 2+occ x 3 at pre
  change 2.495 ≤ occ x 0+occ x 1+occ x 2+occ x 3
  by_contra! bad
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
  have h11 : 0 ≤ -occ x 0 - occ x 1 - occ x 2 - occ x 3 + 499/200 := by linarith only [bad]
  have h12 : 0 ≤ occ x 7 + occ x 9 - 3659/10000 := by linarith only [v0,nt]
  have h13 : 0 ≤ occ x 7 + 57*occ x 9/50 - 2439/6250 := by linarith only [v1,nt]
  have h14 : 0 ≤ occ x 7 + 13*occ x 9/10 - 10383/25000 := by linarith only [v2,nt]
  have h17 : 0 ≤ occ x 7 + 21*occ x 9/10 - 25657/50000 := by linarith only [v5,nt]
  have h18 : 0 ≤ occ x 5 + 6*occ x 7/5 + 8*occ x 9/5 - 73463/100000 := by linarith only [tf]
  have j0 : occ x 9 ≤ 0.255 := by linarith only [tr,pre,h4,h5,h6,h7,h8]
  have t0 : occ x 7 ≤ 0.347 := by linarith only [tr,pre,h4,h5,h6,h8,jm]
  have f0 : occ x 5 ≤ 0.400 := by linarith only [tr,pre,h4,h6,h8,h12]
  have a := nested_pair x hx unit o diag
  have q0 := sub_nonneg.mpr (hw.trans (nested0 _ _ _ _ (sq_nonneg _) j0 t0 f0 a))
  have q1 := sub_nonneg.mpr (hw.trans (nested1 _ _ _ _ (sq_nonneg _) j0 t0 f0 a))
  apply (not_lt.mpr s.ge)
  rcases le_total (occ x 9) (7/50) with l | l
  · exact First0 _ _ _ _ _ _ _ _ _ _ tr h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
      h10 h11 h14 h17 h18 (by linarith only [jm]) (sub_nonneg.mpr l) q1
  rcases le_total (occ x 9) (4/25) with m | m
  · exact First1 _ _ _ _ _ _ _ _ _ _ tr h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
      h10 h11 h12 h13 h14 h17 h18 (sub_nonneg.mpr l) (sub_nonneg.mpr m) q0 q1
  · exact First2 _ _ _ _ _ _ _ _ _ _ tr h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
      h10 h11 h12 h13 h18 (sub_nonneg.mpr m) (by linarith only [j0]) q0

#print axioms target

theorem strong (x : Space) (hx : grade 4 x) (unit : ‖x‖^2=1)
    (o : Antitone (occ x)) (tr : ∑ i, occ x i = 4) (s : ∑ i, occ x i^2 = 56/27)
    (diag : Diagonal x) (hw : 167/135 ≤ wt (coeff x)) : 2.5695 ≤ FourCut.occupation x := by
  obtain ⟨am,jm⟩ := B.extremes _ _ _ hw (high061 x hx unit tr s 0) (low x hx unit tr s 9)
  have tm := B.three _ _ _ _ hw am (o (show (0:Orb) ≤ 1 by decide))
    (o (show (1:Orb) ≤ 2 by decide)) (balanced_top3 x hx unit)
  obtain ⟨n,p,nt,nn,c⟩ := last_pair x hx unit o diag
  have v0 := B.cut0 _ _ _ _ hw nn c
  have v1 := B.cut1 _ _ _ _ hw nn c
  have v2 := B.cut2 _ _ _ _ hw nn c
  have v3 := B.cut3 _ _ _ _ hw nn c
  have v5 := B.cut5 _ _ _ _ hw nn c
  have floor : wt (coeff x) - remW x 9 ≤ 6*occ x 9*(1-occ x 9) := by
    have q := incident x hx 9
    rw [unit] at q
    unfold remW
    linarith only [q]
  have th : 7931/20000 < occ x 7 + 57/50*occ x 9 := by linarith only [v1,nt]
  have tf : 0.75168 < occ x 5+1.2*occ x 7+1.6*occ x 9 := by
    by_contra! bad
    exact (not_lt.mpr bad) (B.nested_cut _ _ _ _ _ hw jm
      (o (show (7:Orb) ≤ 9 by decide)) (o (show (5:Orb) ≤ 7 by decide))
      floor (B.nested91 x hx unit diag o hw th bad))
  have pre := leading x hx unit o tr s diag (by linarith only [hw])
  rw [ten] at tr s
  simp only [FourCut.occupation,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero] at pre ⊢
  rw [←add_assoc,←add_assoc] at pre ⊢
  change 2.47 ≤ occ x 0+occ x 1+occ x 2+occ x 3 at pre
  change 2.5695 ≤ occ x 0+occ x 1+occ x 2+occ x 3
  by_contra! bad
  have h0 := sub_nonneg.mpr (o (show (0:Orb) ≤ 1 by decide))
  have h1 := sub_nonneg.mpr (o (show (1:Orb) ≤ 2 by decide))
  have h2 := sub_nonneg.mpr (o (show (2:Orb) ≤ 3 by decide))
  have h3 := sub_nonneg.mpr (o (show (3:Orb) ≤ 4 by decide))
  have h4 := sub_nonneg.mpr (o (show (4:Orb) ≤ 5 by decide))
  have h5 := sub_nonneg.mpr (o (show (5:Orb) ≤ 6 by decide))
  have h6 := sub_nonneg.mpr (o (show (6:Orb) ≤ 7 by decide))
  have h7 := sub_nonneg.mpr (o (show (7:Orb) ≤ 8 by decide))
  have h8 := sub_nonneg.mpr (o (show (8:Orb) ≤ 9 by decide))
  have h9 : 0 ≤ 36143/50000 - occ x 0 := by linarith only [am]
  have h10 : 0 ≤ -occ x 0 - occ x 1 - occ x 2 + 1619/800 := by linarith only [tm]
  have h11 : 0 ≤ -occ x 0 - occ x 1 - occ x 2 - occ x 3 + 5139/2000 := by linarith only [bad]
  have h12 : 0 ≤ occ x 7 + occ x 9 - 37179/100000 := by linarith only [v0,nt]
  have h13 : 0 ≤ occ x 7 + 57*occ x 9/50 - 7931/20000 := by linarith only [v1,nt]
  have h14 : 0 ≤ occ x 7 + 13*occ x 9/10 - 21107/50000 := by linarith only [v2,nt]
  have h15 : 0 ≤ occ x 7 + 8*occ x 9/5 - 46421/100000 := by linarith only [v3,nt]
  have h17 : 0 ≤ occ x 7 + 21*occ x 9/10 - 1307/2500 := by linarith only [v5,nt]
  have h18 : 0 ≤ occ x 5 + 6*occ x 7/5 + 8*occ x 9/5 - 2349/3125 := by linarith only [tf]
  have j0 : occ x 9 ≤ 0.255 := by linarith only [tr,pre,h4,h5,h6,h7,h8]
  have t0 : occ x 7 ≤ 0.347 := by linarith only [tr,pre,h4,h5,h6,h8,jm]
  have f0 : occ x 5 ≤ 0.400 := by linarith only [tr,pre,h4,h6,h8,h12]
  have a := nested_pair x hx unit o diag
  have q0 := sub_nonneg.mpr (hw.trans (nested0 _ _ _ _ (sq_nonneg _) j0 t0 f0 a))
  have q1 := sub_nonneg.mpr (hw.trans (nested1 _ _ _ _ (sq_nonneg _) j0 t0 f0 a))
  apply (not_lt.mpr s.ge)
  rcases le_total (occ x 9) (7/50) with l | l
  · exact Second0 _ _ _ _ _ _ _ _ _ _ tr h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
      h10 h11 h12 h13 h14 h15 h17 h18 (sub_nonneg.mpr l) q1
  rcases le_total (occ x 9) (4/25) with m | m
  · exact Second1 _ _ _ _ _ _ _ _ _ _ tr h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
      h10 h11 h13 h14 h15 h18 (sub_nonneg.mpr l) (sub_nonneg.mpr m) q0 q1
  · exact Second2 _ _ _ _ _ _ _ _ _ _ tr h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
      h10 h11 h12 h13 h18 (sub_nonneg.mpr m) (by linarith only [j0]) q0

#print axioms strong

end Spec91
