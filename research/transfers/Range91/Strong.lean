import Range91.Leading
import Range91.Lines
import Range91.Spectrum0
import Range91.Spectrum1
import Range91.Spectrum2

/-! A strengthened common-frame occupation bound at 91.5475,
using paired deletion rows and two nested quadratic constraints. -/
noncomputable section
namespace Range91
open Fock16 Purity16 Finset CPair SharedR
set_option maxHeartbeats 9200000

theorem strong (x : Space) (hx : grade 4 x) (unit : ‖x‖^2=1)
    (o : Antitone (occ x)) (tr : ∑ i, occ x i = 4) (s : ∑ i, occ x i^2 = 56/27)
    (diag : Diagonal x) (hw : 497/400 ≤ wt (coeff x)) : 2.5879 ≤ FourCut.occupation x := by
  have h : 1.2425 ≤ wt (coeff x) := by linarith only [hw]
  obtain ⟨am,jm⟩ := extremes _ _ _ h (high061 x hx unit tr s 0) (low x hx unit tr s 9)
  obtain ⟨f,k⟩ := same_tail91 x hx unit diag o
  have floor : wt (coeff x) - remW x 9 ≤ 6*occ x 9*(1-occ x 9) := by
    have q := incident x hx 9
    rw [unit] at q
    unfold remW
    linarith only [q]
  have th := FreshCap.first_cut _ _ _ _ h jm floor f
  have ti := FreshCap.second_cut _ _ _ _ h jm floor k
  have tf : 0.75719 < occ x 5+1.2*occ x 7+1.6*occ x 9 := by
    by_contra! bad
    exact (not_lt.mpr bad) (FreshCap.nested_cut _ _ _ _ _ h jm
      (o (show (7:Orb) ≤ 9 by decide)) (o (show (5:Orb) ≤ 7 by decide))
      floor (nested91 x hx unit diag o hw th bad))
  have tm := three _ _ _ _ h am (o (show (0:Orb) ≤ 1 by decide))
    (o (show (1:Orb) ≤ 2 by decide)) (balanced_top3 x hx unit)
  have pre := leading x hx unit o tr s diag hw
  obtain ⟨n,p,nt,nn,c⟩ := last_pair x hx unit o diag
  have v0 := cut0 _ _ _ _ hw nn c
  have v1 := cut1 _ _ _ _ hw nn c
  have v2 := cut2 _ _ _ _ hw nn c
  have v3 := cut3 _ _ _ _ hw nn c
  rw [ten] at tr s
  simp only [FourCut.occupation,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero] at pre ⊢
  rw [←add_assoc,←add_assoc] at pre ⊢
  change 2.5578 ≤ occ x 0+occ x 1+occ x 2+occ x 3 at pre
  change 2.5879 ≤ occ x 0+occ x 1+occ x 2+occ x 3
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
  have h9 : 0 ≤ 3603/5000 - occ x 0 := by linarith only [am]
  have h10 : 0 ≤ -occ x 0 - occ x 1 - occ x 2 + 101/50 := by linarith only [tm]
  have h11 : 0 ≤ -occ x 0 - occ x 1 - occ x 2 - occ x 3 + 25879/10000 := by linarith only [bad]
  have h12 : 0 ≤ occ x 7 + occ x 9 - 18699/50000 := by linarith only [v0,nt]
  have h13 : 0 ≤ occ x 7 + 13*occ x 9/10 - 42467/100000 := by linarith only [v1,nt]
  have h14 : 0 ≤ occ x 7 + 19*occ x 9/10 - 25201/50000 := by linarith only [v2,nt]
  have h15 : 0 ≤ occ x 7 + 21*occ x 9/10 - 52639/100000 := by linarith only [v3,nt]
  have h16 : 0 ≤ occ x 5 + 6*occ x 7/5 + 8*occ x 9/5 - 75719/100000 := by linarith only [tf]
  have j0 : occ x 9 ≤ 0.241 := by linarith only [tr,pre,h4,h5,h6,h7,h8]
  have t0 : occ x 7 ≤ 0.321 := by linarith only [tr,pre,h4,h5,h6,h8,jm]
  have f0 : occ x 5 ≤ 0.348 := by linarith only [tr,pre,h4,h6,h8,h12]
  have a := nested_pair x hx unit o diag
  have q0 := sub_nonneg.mpr (hw.trans (nested0 _ _ _ _ (sq_nonneg _) j0 t0 f0 a))
  have q1 := sub_nonneg.mpr (hw.trans (nested1 _ _ _ _ (sq_nonneg _) j0 t0 f0 a))
  apply (not_lt.mpr s.ge)
  rcases le_total (occ x 9) (123/1000) with l | l
  · exact spectrum0 _ _ _ _ _ _ _ _ _ _ tr h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
      h10 h11 h12 h13 h14 h15 h16 (sub_nonneg.mpr l) q1
  rcases le_total (occ x 9) (81/500) with m | m
  · exact spectrum1 _ _ _ _ _ _ _ _ _ _ tr h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
      h10 h11 h12 h13 h14 h16 (sub_nonneg.mpr l) (sub_nonneg.mpr m) q0 q1
  · exact spectrum2 _ _ _ _ _ _ _ _ _ _ tr h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
      h10 h11 h12 h13 h15 h16 (sub_nonneg.mpr m) (by linarith only [j0]) q0

#print axioms strong
end Range91
