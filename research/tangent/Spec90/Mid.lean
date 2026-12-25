import Spec90.CutsM
import Spec90.Triple
import Spec90.MLower
import Spec90.MMix0
import Spec90.MMix1
import New90.Second

/-! Joint spectral restrictions for the actual four-form. -/
noncomputable section
namespace Spec90
open Fock16 Purity16 Finset CPair SharedR Range91
set_option maxHeartbeats 9200000

theorem mid (x : Space) (hx : grade 4 x) (unit : ‖x‖^2=1)
    (o : Antitone (occ x)) (tr : ∑ i, occ x i = 4) (s : ∑ i, occ x i^2 = 56/27)
    (diag : Diagonal x) (hw : 109/90 ≤ wt (coeff x)) :
    2.5745 ≤ FourCut.occupation x ∧
    (FourCut.occupation x ≤ 2.597 →
      3.1835 ≤ FourCut.occupation x + 0.44*(occ x 0+occ x 1)) := by
  have jf := M.floor x hx unit tr s 9 hw
  have five := New91.top5 x hx unit (109/90) 2.93195 hw
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨am,_⟩ := M.extremes _ _ _ hw (high061 x hx unit tr s 0) (low x hx unit tr s 9)
  have tm := M.triple x hx unit hw
  have tail : 0.187 ≤ occ x 8 + occ x 9 := by
    linarith only [M.floor x hx unit tr s 8 hw,jf]
  have sep := New90.second x hx unit (by linarith only [hw]) (by linarith only [am]) tail
  obtain ⟨n,p,nt,nn,c⟩ := last_pair x hx unit o diag
  have v0 := M.cut0 _ _ _ _ hw nn c
  have v1 := M.cut1 _ _ _ _ hw nn c
  have v2 := M.cut2 _ _ _ _ hw nn c
  have v3 := M.cut3 _ _ _ _ hw nn c
  have v4 := M.cut4 _ _ _ _ hw nn c
  have v5 := M.cut5 _ _ _ _ hw nn c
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
  have h9 : 0 ≤ 18339/25000 - occ x 0 := by linarith only [am]
  have h10 : 0 ≤ -occ x 0 - occ x 1 - occ x 2 + 1019/500 := by linarith only [tm]
  have h12 : 0 ≤ occ x 7 + occ x 9 - 18077/50000 := by linarith only [v0,nt]
  have h13 : 0 ≤ occ x 7 + 57*occ x 9/50 - 7711/20000 := by linarith only [v1,nt]
  have h14 : 0 ≤ occ x 7 + 13*occ x 9/10 - 20513/50000 := by linarith only [v2,nt]
  have h15 : 0 ≤ occ x 7 + 8*occ x 9/5 - 45057/100000 := by linarith only [v3,nt]
  have h16 : 0 ≤ occ x 7 + 19*occ x 9/10 - 24259/50000 := by linarith only [v4,nt]
  have h17 : 0 ≤ occ x 7 + 21*occ x 9/10 - 25299/50000 := by linarith only [v5,nt]
  have h18 : 0 ≤ -occ x 0 - occ x 1 - occ x 2 - occ x 3 - occ x 4 + 58639/20000 := by linarith only [five]
  have h19 : 0 ≤ -23*occ x 0/20 + occ x 8 + occ x 9 + 293/500 := by linarith only [sep]
  have h20 : 0 ≤ occ x 9 - 9369/100000 := by linarith only [jf]
  have h21 : 0 ≤ 2/5 - occ x 9 := by linarith only [tr,h0,h1,h2,h3,h4,h5,h6,h7,h8]
  have pre : 2.5745 ≤ occ x 0+occ x 1+occ x 2+occ x 3 := by
    by_contra! bad
    have h11 : 0 ≤ -occ x 0 - occ x 1 - occ x 2 - occ x 3 + 5149/2000 := by linarith only [bad]
    apply (not_lt.mpr s.ge)
    exact MLower _ _ _ _ _ _ _ _ _ _ tr h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
      h12 h13 h14 h15 h17 h18 h19 h20 h21
  refine ⟨pre,?_⟩
  intro small
  by_contra! bad
  have h11 : 0 ≤ -occ x 0 - occ x 1 - occ x 2 - occ x 3 + 2597/1000 := by linarith only [small]
  have h22 : 0 ≤ -36*occ x 0/25 - 36*occ x 1/25 - occ x 2 - occ x 3 + 6367/2000 := by linarith only [bad]
  have j0 : occ x 9 ≤ 0.255 := by linarith only [tr,pre,h4,h5,h6,h7,h8]
  have t0 : occ x 7 ≤ 0.347 := by linarith only [tr,pre,h4,h5,h6,h8,jf]
  have f0 : occ x 5 ≤ 0.400 := by linarith only [tr,pre,h4,h6,h8,h12]
  have a := nested_pair x hx unit o diag
  have q2 := sub_nonneg.mpr (hw.trans (Spec91.nested2 _ _ _ _ (sq_nonneg _) j0 t0 f0 a))
  apply (not_lt.mpr s.ge)
  rcases le_total (occ x 9) (103/1000) with le | le
  · exact MMix0 _ _ _ _ _ _ _ _ _ _ tr h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
      h14 h17 h18 h19 (sub_nonneg.mpr le) h22 q2
  · exact MMix1 _ _ _ _ _ _ _ _ _ _ tr h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
      h12 h13 h14 h15 h16 h17 h18 h19 (sub_nonneg.mpr le) (by linarith only [j0]) h22 q2

#print axioms mid
end Spec90
