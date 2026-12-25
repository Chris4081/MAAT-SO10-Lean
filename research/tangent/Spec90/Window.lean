import Spec90.CutsA
import Spec90.High
import Spec90.Direct
import Spec90.DirectMix
import New90.Ninety

/-! Joint spectral restrictions for the actual four-form. -/
noncomputable section
namespace Spec90
open Fock16 Purity16 Finset CPair SharedR Range91
set_option maxHeartbeats 9200000

theorem window (x : Space) (hx : grade 4 x) (unit : ‖x‖^2=1)
    (o : Antitone (occ x)) (tr : ∑ i, occ x i = 4) (s : ∑ i, occ x i^2 = 56/27)
    (diag : Diagonal x) (hw : 32/27 ≤ wt (coeff x)) :
    2.481 ≤ FourCut.occupation x ∧
    3.1 ≤ FourCut.occupation x + 0.44*(occ x 0+occ x 1) := by
  have jf := A.floor x hx unit tr s 9 hw
  have five := New91.top5 x hx unit (32/27) 2.952904 hw
    (by norm_num) (by norm_num) (by norm_num)
  have am := ceiling x hx unit tr s 0 hw
  have tm := A.three _ _ _ _ hw (by linarith only [am] : occ x 0 ≤ 0.74426)
    (o (show (0:Orb) ≤ 1 by decide)) (o (show (1:Orb) ≤ 2 by decide)) (balanced_top3 x hx unit)
  have tail : 0.16 ≤ occ x 8 + occ x 9 := by
    linarith only [A.floor x hx unit tr s 8 hw,jf]
  have sep := New90.oblique90 x hx unit (by linarith only [hw]) (by linarith only [am]) tail
  obtain ⟨n,p,nt,nn,c⟩ := last_pair x hx unit o diag
  have v0 := A.cut0 _ _ _ _ hw nn c
  have v1 := A.cut1 _ _ _ _ hw nn c
  have v2 := A.cut2 _ _ _ _ hw nn c
  have v3 := A.cut3 _ _ _ _ hw nn c
  have v4 := A.cut4 _ _ _ _ hw nn c
  have v5 := A.cut5 _ _ _ _ hw nn c
  rw [ten] at tr s
  have l : FourCut.occupation x = occ x 0+occ x 1+occ x 2+occ x 3 := by
    simp only [FourCut.occupation,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,←add_assoc]
    rfl
  rw [l]
  have h0 := sub_nonneg.mpr (o (show (0:Orb) ≤ 1 by decide))
  have h1 := sub_nonneg.mpr (o (show (1:Orb) ≤ 2 by decide))
  have h2 := sub_nonneg.mpr (o (show (2:Orb) ≤ 3 by decide))
  have h3 := sub_nonneg.mpr (o (show (3:Orb) ≤ 4 by decide))
  have h4 := sub_nonneg.mpr (o (show (4:Orb) ≤ 5 by decide))
  have h5 := sub_nonneg.mpr (o (show (5:Orb) ≤ 6 by decide))
  have h6 := sub_nonneg.mpr (o (show (6:Orb) ≤ 7 by decide))
  have h7 := sub_nonneg.mpr (o (show (7:Orb) ≤ 8 by decide))
  have h8 := sub_nonneg.mpr (o (show (8:Orb) ≤ 9 by decide))
  have h9 : 0 ≤ 74163/100000 - occ x 0 := by linarith only [am]
  have h10 : 0 ≤ -occ x 0 - occ x 1 - occ x 2 + 206039/100000 := by linarith only [tm]
  have h12 : 0 ≤ occ x 7 + occ x 9 - 8787/25000 := by linarith only [v0,nt]
  have h13 : 0 ≤ occ x 7 + 57*occ x 9/50 - 37477/100000 := by linarith only [v1,nt]
  have h14 : 0 ≤ occ x 7 + 13*occ x 9/10 - 39861/100000 := by linarith only [v2,nt]
  have h15 : 0 ≤ occ x 7 + 8*occ x 9/5 - 43719/100000 := by linarith only [v3,nt]
  have h16 : 0 ≤ occ x 7 + 19*occ x 9/10 - 23499/50000 := by linarith only [v4,nt]
  have h17 : 0 ≤ occ x 7 + 21*occ x 9/10 - 48951/100000 := by linarith only [v5,nt]
  have h18 : 0 ≤ -occ x 0 - occ x 1 - occ x 2 - occ x 3 - occ x 4 + 369113/125000 := by linarith only [five]
  have h19 : 0 ≤ -23*occ x 0/20 + occ x 8 + occ x 9 + 61/100 := by linarith only [sep]
  have h20 : 0 ≤ occ x 9 - 4049/50000 := by linarith only [jf]
  have h21 : 0 ≤ 2/5 - occ x 9 := by linarith only [tr,h0,h1,h2,h3,h4,h5,h6,h7,h8]
  constructor
  · by_contra! bad
    have h11 : 0 ≤ -occ x 0 - occ x 1 - occ x 2 - occ x 3 + 2481/1000 := by linarith only [bad]
    apply (not_lt.mpr s.ge)
    exact Direct _ _ _ _ _ _ _ _ _ _ tr h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
      h13 h14 h15 h16 h17 h18 h19 h20
  · by_contra! bad
    have h11 : 0 ≤ -36*occ x 0/25 - 36*occ x 1/25 - occ x 2 - occ x 3 + 31/10 := by linarith only [bad]
    apply (not_lt.mpr s.ge)
    exact DirectMix _ _ _ _ _ _ _ _ _ _ tr h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
      h12 h13 h14 h16 h17 h18 h19 h21

#print axioms window
end Spec90
