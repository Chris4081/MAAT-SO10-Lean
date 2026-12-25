import Proj91.Corners
import Proj91.Anchors

/-! A joint two-plus-two exclusion at W ≥ 11/9, before any choice
of spectral frame. Decimal constants are rational Lean expressions. -/
noncomputable section
namespace Proj91
open Fock16 Purity16 FourCut
open CPair (occ)
set_option maxHeartbeats 4400000

theorem piece0 (x : Space) (hx : grade 4 x) (unit : ‖x‖^2 = 1)
    (low : 2.552 ≤ occupation x) (hi : occupation x ≤ 2.586)
    (mixed : 3.483 ≤ occupation x + 0.65*(occ x 0 + occ x 1))
    (va : 0 ≤ Vout x) (vb : Vout x ≤ 0.23) : CPair.wt (CPair.coeff x) < 11/9 := by
  apply corners x hx unit low hi mixed 1.8342087 0.3200694 0.1237671 (0.0619018*0.9485263) _ _ (by norm_num)
    (by norm_num) va vb
  · apply weighted x hx unit (1.8342087-4*0.3200694) (0.8254843+0.0619018^2/1.8342087) 1.1664688
      (0.0619018^2/0.0149025+1/0.8254843) 1.8342087 0.0619018 0.8254843 (0.0619018^2/0.0149025) 0.0149025 0.9485263 0.3200694 0.1237671
      <;> first | exact anchor0 | norm_num [fit]
  all_goals norm_num [score,cap]

theorem piece1 (x : Space) (hx : grade 4 x) (unit : ‖x‖^2 = 1)
    (low : 2.552 ≤ occupation x) (hi : occupation x ≤ 2.586)
    (mixed : 3.483 ≤ occupation x + 0.65*(occ x 0 + occ x 1))
    (va : 0.23 ≤ Vout x) (vb : Vout x ≤ 0.395) : CPair.wt (CPair.coeff x) < 11/9 := by
  apply corners x hx unit low hi mixed 1.9588586 0.3582112 0.1344178 (0.1721533*0.9463192) _ _ (by norm_num)
    (by norm_num) va vb
  · apply weighted x hx unit (1.9588586-4*0.3582112) (0.8169564+0.1721533^2/1.9588586) 1.2116029
      (0.1721533^2/0.0910254+1/0.8169564) 1.9588586 0.1721533 0.8169564 (0.1721533^2/0.0910254) 0.0910254 0.9463192 0.3582112 0.1344178
      <;> first | exact anchor1 | norm_num [fit]
  all_goals norm_num [score,cap]

theorem piece2 (x : Space) (hx : grade 4 x) (unit : ‖x‖^2 = 1)
    (low : 2.552 ≤ occupation x) (hi : occupation x ≤ 2.586)
    (mixed : 3.483 ≤ occupation x + 0.65*(occ x 0 + occ x 1))
    (va : 0.395 ≤ Vout x) (vb : Vout x ≤ 0.49) : CPair.wt (CPair.coeff x) < 11/9 := by
  apply corners x hx unit low hi mixed 2.0944493 0.3983887 0.1442727 (0.2523576*0.944869) _ _ (by norm_num)
    (by norm_num) va vb
  · apply weighted x hx unit (2.0944493-4*0.3983887) (0.8108745+0.2523576^2/2.0944493) 1.2639876
      (0.2523576^2/0.1567404+1/0.8108745) 2.0944493 0.2523576 0.8108745 (0.2523576^2/0.1567404) 0.1567404 0.944869 0.3983887 0.1442727
      <;> first | exact anchor2 | norm_num [fit]
  all_goals norm_num [score,cap]

theorem piece3 (x : Space) (hx : grade 4 x) (unit : ‖x‖^2 = 1)
    (low : 2.552 ≤ occupation x) (hi : occupation x ≤ 2.586)
    (mixed : 3.483 ≤ occupation x + 0.65*(occ x 0 + occ x 1))
    (va : 0.49 ≤ Vout x) (vb : Vout x ≤ 0.57) : CPair.wt (CPair.coeff x) < 11/9 := by
  apply corners x hx unit low hi mixed 2.1444627 0.4130626 0.1274616 (0.2905646*0.9521544) _ _ (by norm_num)
    (by norm_num) va vb
  · apply weighted x hx unit (2.1444627-4*0.4130626) (0.8165232+0.2905646^2/2.1444627) 1.292944
      (0.2905646^2/0.1839887+1/0.8165232) 2.1444627 0.2905646 0.8165232 (0.2905646^2/0.1839887) 0.1839887 0.9521544 0.4130626 0.1274616
      <;> first | exact anchor3 | norm_num [fit]
  all_goals norm_num [score,cap]

theorem piece4 (x : Space) (hx : grade 4 x) (unit : ‖x‖^2 = 1)
    (low : 2.552 ≤ occupation x) (hi : occupation x ≤ 2.586)
    (mixed : 3.483 ≤ occupation x + 0.65*(occ x 0 + occ x 1))
    (va : 0.57 ≤ Vout x) (vb : Vout x ≤ 0.61) : CPair.wt (CPair.coeff x) < 11/9 := by
  apply corners x hx unit low hi mixed 2.2462766 0.4422835 0.1116564 (0.3468434*0.9594483) _ _ (by norm_num)
    (by norm_num) va vb
  · apply weighted x hx unit (2.2462766-4*0.4422835) (0.8230543+0.3468434^2/2.2462766) 1.3430742
      (0.3468434^2/0.2196409+1/0.8230543) 2.2462766 0.3468434 0.8230543 (0.3468434^2/0.2196409) 0.2196409 0.9594483 0.4422835 0.1116564
      <;> first | exact anchor4 | norm_num [fit]
  all_goals norm_num [score,cap]

theorem piece5 (x : Space) (hx : grade 4 x) (unit : ‖x‖^2 = 1)
    (low : 2.552 ≤ occupation x) (hi : occupation x ≤ 2.586)
    (mixed : 3.483 ≤ occupation x + 0.65*(occ x 0 + occ x 1))
    (va : 0.61 ≤ Vout x) (vb : Vout x ≤ 0.645) : CPair.wt (CPair.coeff x) < 11/9 := by
  apply corners x hx unit low hi mixed 2.2961942 0.4562968 0.1054377 (0.3732424*0.9623044) _ _ (by norm_num)
    (by norm_num) va vb
  · apply weighted x hx unit (2.2961942-4*0.4562968) (0.8259595+0.3732424^2/2.2961942) 1.3672441
      (0.3732424^2/0.2361252+1/0.8259595) 2.2961942 0.3732424 0.8259595 (0.3732424^2/0.2361252) 0.2361252 0.9623044 0.4562968 0.1054377
      <;> first | exact anchor5 | norm_num [fit]
  all_goals norm_num [score,cap]

theorem piece6 (x : Space) (hx : grade 4 x) (unit : ‖x‖^2 = 1)
    (low : 2.552 ≤ occupation x) (hi : occupation x ≤ 2.586)
    (mixed : 3.483 ≤ occupation x + 0.65*(occ x 0 + occ x 1))
    (va : 0.645 ≤ Vout x) (vb : Vout x ≤ 0.7) : CPair.wt (CPair.coeff x) < 11/9 := by
  apply corners x hx unit low hi mixed 2.5447831 0.5240269 0.0770159 (0.5037039*0.9744706) _ _ (by norm_num)
    (by norm_num) va vb
  · apply weighted x hx unit (2.5447831-4*0.5240269) (0.8409271+0.5037039^2/2.5447831) 1.4883229
      (0.5037039^2/0.3169085+1/0.8409271) 2.5447831 0.5037039 0.8409271 (0.5037039^2/0.3169085) 0.3169085 0.9744706 0.5240269 0.0770159
      <;> first | exact anchor6 | norm_num [fit]
  all_goals norm_num [score,cap]

theorem piece7 (x : Space) (hx : grade 4 x) (unit : ‖x‖^2 = 1)
    (low : 2.552 ≤ occupation x) (hi : occupation x ≤ 2.586)
    (mixed : 3.483 ≤ occupation x + 0.65*(occ x 0 + occ x 1))
    (va : 0.7 ≤ Vout x) (vb : Vout x ≤ 0.724) : CPair.wt (CPair.coeff x) < 11/9 := by
  apply corners x hx unit low hi mixed 3.0144176 0.6438025 0.0153775 (0.7515337*0.9955195) _ _ (by norm_num)
    (by norm_num) va vb
  · apply weighted x hx unit (3.0144176-4*0.6438025) (0.874449+0.7515337^2/3.0144176) 1.724864
      (0.7515337^2/0.4680194+1/0.874449) 3.0144176 0.7515337 0.874449 (0.7515337^2/0.4680194) 0.4680194 0.9955195 0.6438025 0.0153775
      <;> first | exact anchor7 | norm_num [fit]
  all_goals norm_num [score,cap]

theorem contrast (x : Space) (hx : grade 4 x) (unit : ‖x‖^2 = 1)
    (low : 2.552 ≤ occupation x) (hi : occupation x ≤ 2.586)
    (mixed : 3.483 ≤ occupation x + 0.65*(occ x 0 + occ x 1)) :
    CPair.wt (CPair.coeff x) < 11/9 := by
  have v0 : 0 ≤ Vout x := Real.sqrt_nonneg _
  have vb : Vout x ≤ 0.724 := by
    obtain ⟨hl,_,_,_,q,_⟩ := four x hx unit
    have h := pow_le_pow_left₀ (sub_nonneg.mpr hl) (sub_le_sub_left low 4) 2
    apply le_of_sq_le_sq _ (by norm_num)
    linarith only [q,h,sq_nonneg (Yout x)]
  rcases le_or_gt (Vout x) 0.23 with h0|h0
  · exact piece0 x hx unit low hi mixed v0 h0
  rcases le_or_gt (Vout x) 0.395 with h1|h1
  · exact piece1 x hx unit low hi mixed h0.le h1
  rcases le_or_gt (Vout x) 0.49 with h2|h2
  · exact piece2 x hx unit low hi mixed h1.le h2
  rcases le_or_gt (Vout x) 0.57 with h3|h3
  · exact piece3 x hx unit low hi mixed h2.le h3
  rcases le_or_gt (Vout x) 0.61 with h4|h4
  · exact piece4 x hx unit low hi mixed h3.le h4
  rcases le_or_gt (Vout x) 0.645 with h5|h5
  · exact piece5 x hx unit low hi mixed h4.le h5
  rcases le_or_gt (Vout x) 0.7 with h6|h6
  · exact piece6 x hx unit low hi mixed h5.le h6
  exact piece7 x hx unit low hi mixed h6.le vb

end Proj91
#print axioms Proj91.piece0
#print axioms Proj91.piece1
#print axioms Proj91.piece2
#print axioms Proj91.piece3
#print axioms Proj91.piece4
#print axioms Proj91.piece5
#print axioms Proj91.piece6
#print axioms Proj91.piece7
#print axioms Proj91.contrast
