import Proj90.CornersB
import Proj90.AnchorsB

/-! Adaptive two-plus-two exclusion at W ≥ 109/90. Neither an orbital
ordering nor a reality hypothesis is needed here. -/
noncomputable section
namespace Proj90.Adapt
open Fock16 Purity16 FourCut Proj91
open CPair (occ)
set_option maxHeartbeats 4400000

theorem piece0 (x : Space) (hx : grade 4 x) (unit : ‖x‖^2 = 1)
    (low : 2.5745 ≤ occupation x) (hi : occupation x ≤ 2.597)
    (mixed : 3.1835 ≤ occupation x + 0.44*(occ x 0 + occ x 1))
    (va : 0 ≤ Vout x) (vb : Vout x ≤ 0.075) : CPair.wt (CPair.coeff x) < 109/90 := by
  apply corners x hx unit low hi mixed 1.77206269 0.30178939 0.08693873 (0.01991232*0.96320566) _ _ (by norm_num)
    (by norm_num) va vb
  · apply tilt x hx unit (1.77206269-4*0.30178939) (0.84024302+0.01991232^2/1.77206269) 1.15543506
      1.44472702 1.77206269 0.01991232 0.84024302 0.32599296 0.0015574 0.00162902 0.96320566 0.30178939 0.08693873
      <;> first | exact anchor0 | norm_num [fit,fees]
  all_goals norm_num [score,cap]

theorem piece1 (x : Space) (hx : grade 4 x) (unit : ‖x‖^2 = 1)
    (low : 2.5745 ≤ occupation x) (hi : occupation x ≤ 2.597)
    (mixed : 3.1835 ≤ occupation x + 0.44*(occ x 0 + occ x 1))
    (va : 0.075 ≤ Vout x) (vb : Vout x ≤ 0.15) : CPair.wt (CPair.coeff x) < 109/90 := by
  apply corners x hx unit low hi mixed 1.78189624 0.30446375 0.08746867 (0.05991925*0.96311603) _ _ (by norm_num)
    (by norm_num) va vb
  · apply tilt x hx unit (1.78189624-4*0.30446375) (0.83998881+0.05991925^2/1.78189624) 1.15977587
      1.45159054 1.78189624 0.05991925 0.83998881 0.32220013 0.01375083 0.01405704 0.96311603 0.30446375 0.08746867
      <;> first | exact anchor1 | norm_num [fit,fees]
  all_goals norm_num [score,cap]

theorem piece2 (x : Space) (hx : grade 4 x) (unit : ‖x‖^2 = 1)
    (low : 2.5745 ≤ occupation x) (hi : occupation x ≤ 2.597)
    (mixed : 3.1835 ≤ occupation x + 0.44*(occ x 0 + occ x 1))
    (va : 0.15 ≤ Vout x) (vb : Vout x ≤ 0.24) : CPair.wt (CPair.coeff x) < 109/90 := by
  apply corners x hx unit low hi mixed 1.80530367 0.31097302 0.0887868 (0.10460411*0.96288041) _ _ (by norm_num)
    (by norm_num) va vb
  · apply tilt x hx unit (1.80530367-4*0.31097302) (0.83911758+0.10460411^2/1.80530367) 1.1698376
      1.46776941 1.80530367 0.10460411 0.83911758 0.31188916 0.03963909 0.03834559 0.96288041 0.31097302 0.0887868
      <;> first | exact anchor2 | norm_num [fit,fees]
  all_goals norm_num [score,cap]

theorem piece3 (x : Space) (hx : grade 4 x) (unit : ‖x‖^2 = 1)
    (low : 2.5745 ≤ occupation x) (hi : occupation x ≤ 2.597)
    (mixed : 3.1835 ≤ occupation x + 0.44*(occ x 0 + occ x 1))
    (va : 0.24 ≤ Vout x) (vb : Vout x ≤ 0.34) : CPair.wt (CPair.coeff x) < 109/90 := by
  apply corners x hx unit low hi mixed 1.85274015 0.32446933 0.091527 (0.15761975*0.96237499) _ _ (by norm_num)
    (by norm_num) va vb
  · apply tilt x hx unit (1.85274015-4*0.32446933) (0.83720003+0.15761975^2/1.85274015) 1.18962071
      1.50020103 1.85274015 0.15761975 0.83720003 0.29092202 0.08125767 0.0703366 0.96237499 0.32446933 0.091527
      <;> first | exact anchor3 | norm_num [fit,fees]
  all_goals norm_num [score,cap]

theorem piece4 (x : Space) (hx : grade 4 x) (unit : ‖x‖^2 = 1)
    (low : 2.5745 ≤ occupation x) (hi : occupation x ≤ 2.597)
    (mixed : 3.1835 ≤ occupation x + 0.44*(occ x 0 + occ x 1))
    (va : 0.34 ≤ Vout x) (vb : Vout x ≤ 0.43) : CPair.wt (CPair.coeff x) < 109/90 := by
  apply corners x hx unit low hi mixed 1.92352756 0.34515671 0.08848762 (0.21253344*0.96448414) _ _ (by norm_num)
    (by norm_num) va vb
  · apply tilt x hx unit (1.92352756-4*0.34515671) (0.83605707+0.21253344^2/1.92352756) 1.22027523
      1.55056116 1.92352756 0.21253344 0.83605707 0.24395577 0.12743081 0.08801916 0.96448414 0.34515671 0.08848762
      <;> first | exact anchor4 | norm_num [fit,fees]
  all_goals norm_num [score,cap]

theorem piece5 (x : Space) (hx : grade 4 x) (unit : ‖x‖^2 = 1)
    (low : 2.5745 ≤ occupation x) (hi : occupation x ≤ 2.597)
    (mixed : 3.1835 ≤ occupation x + 0.44*(occ x 0 + occ x 1))
    (va : 0.43 ≤ Vout x) (vb : Vout x ≤ 0.48) : CPair.wt (CPair.coeff x) < 109/90 := by
  apply corners x hx unit low hi mixed 1.98347893 0.36341711 0.06421586 (0.25231173*0.97466785) _ _ (by norm_num)
    (by norm_num) va vb
  · apply tilt x hx unit (1.98347893-4*0.36341711) (0.84056893+0.25231173^2/1.98347893) 1.24997203
      1.60002574 1.98347893 0.25231173 0.84056893 0.14787985 0.15513682 0.06440017 0.97466785 0.36341711 0.06421586
      <;> first | exact anchor5 | norm_num [fit,fees]
  all_goals norm_num [score,cap]

theorem piece6 (x : Space) (hx : grade 4 x) (unit : ‖x‖^2 = 1)
    (low : 2.5745 ≤ occupation x) (hi : occupation x ≤ 2.597)
    (mixed : 3.1835 ≤ occupation x + 0.44*(occ x 0 + occ x 1))
    (va : 0.48 ≤ Vout x) (vb : Vout x ≤ 0.515) : CPair.wt (CPair.coeff x) < 109/90 := by
  apply corners x hx unit low hi mixed 2.02960692 0.37784738 0.0487378 (0.27605329*0.98100933) _ _ (by norm_num)
    (by norm_num) va vb
  · apply tilt x hx unit (2.02960692-4*0.37784738) (0.84290322+0.27605329^2/2.02960692) 1.27014357
      1.63652343 2.02960692 0.27605329 0.84290322 0.06395014 0.16928987 0.03100008 0.98100933 0.37784738 0.0487378
      <;> first | exact anchor6 | norm_num [fit,fees]
  all_goals norm_num [score,cap]

theorem piece7 (x : Space) (hx : grade 4 x) (unit : ‖x‖^2 = 1)
    (low : 2.5745 ≤ occupation x) (hi : occupation x ≤ 2.597)
    (mixed : 3.1835 ≤ occupation x + 0.44*(occ x 0 + occ x 1))
    (va : 0.515 ≤ Vout x) (vb : Vout x ≤ 0.55) : CPair.wt (CPair.coeff x) < 109/90 := by
  apply corners x hx unit low hi mixed 2.07720281 0.39235188 0.037442 (0.29920606*0.98560131) _ _ (by norm_num)
    (by norm_num) va vb
  · apply tilt x hx unit (2.07720281-4*0.39235188) (0.84499739+0.29920606^2/2.07720281) 1.2903136
      1.67305246 2.07720281 0.29920606 0.84499739 0.00598592 0.18284558 0.00310569 0.98560131 0.39235188 0.037442
      <;> first | exact anchor7 | norm_num [fit,fees]
  all_goals norm_num [score,cap]

theorem piece8 (x : Space) (hx : grade 4 x) (unit : ‖x‖^2 = 1)
    (low : 2.5745 ≤ occupation x) (hi : occupation x ≤ 2.597)
    (mixed : 3.1835 ≤ occupation x + 0.44*(occ x 0 + occ x 1))
    (va : 0.55 ≤ Vout x) (vb : Vout x ≤ 0.59) : CPair.wt (CPair.coeff x) < 109/90 := by
  apply corners x hx unit low hi mixed 2.12283739 0.40556982 0.02691109 (0.32305787*0.98978555) _ _ (by norm_num)
    (by norm_num) va vb
  · apply tilt x hx unit (2.12283739-4*0.40556982) (0.84829362+0.32305787^2/2.12283739) 1.31057679
      1.70872897 2.12283739 0.32305787 0.84829362 0.00041309 0.19695792 0.00021326 0.98978555 0.40556982 0.02691109
      <;> first | exact anchor8 | norm_num [fit,fees]
  all_goals norm_num [score,cap]

theorem piece9 (x : Space) (hx : grade 4 x) (unit : ‖x‖^2 = 1)
    (low : 2.5745 ≤ occupation x) (hi : occupation x ≤ 2.597)
    (mixed : 3.1835 ≤ occupation x + 0.44*(occ x 0 + occ x 1))
    (va : 0.59 ≤ Vout x) (vb : Vout x ≤ 0.65) : CPair.wt (CPair.coeff x) < 109/90 := by
  apply corners x hx unit low hi mixed 2.32127149 0.46149632 0.0 (0.42137224*1.0) _ _ (by norm_num)
    (by norm_num) va vb
  · apply tilt x hx unit (2.32127149-4*0.46149632) (0.86029229+0.42137224^2/2.32127149) 1.39827883
      1.85977515 2.32127149 0.42137224 0.86029229 0.00197545 0.25460251 0.00097248 1.0 0.46149632 0.0
      <;> first | exact anchor9 | norm_num [fit,fees]
  all_goals norm_num [score,cap]

theorem piece10 (x : Space) (hx : grade 4 x) (unit : ‖x‖^2 = 1)
    (low : 2.5745 ≤ occupation x) (hi : occupation x ≤ 2.597)
    (mixed : 3.1835 ≤ occupation x + 0.44*(occ x 0 + occ x 1))
    (va : 0.65 ≤ Vout x) (vb : Vout x ≤ 0.713) : CPair.wt (CPair.coeff x) < 109/90 := by
  apply corners x hx unit low hi mixed 2.81566098 0.59301074 0.0 (0.6574521*1.0) _ _ (by norm_num)
    (by norm_num) va vb
  · apply tilt x hx unit (2.81566098-4*0.59301074) (0.88311478+0.6574521^2/2.81566098) 1.62963948
      2.22265022 2.81566098 0.6574521 0.88311478 0.0111739 0.39644633 0.00516527 1.0 0.59301074 0.0
      <;> first | exact anchor10 | norm_num [fit,fees]
  all_goals norm_num [score,cap]

theorem contrast (x : Space) (hx : grade 4 x) (unit : ‖x‖^2 = 1)
    (low : 2.5745 ≤ occupation x) (hi : occupation x ≤ 2.597)
    (mixed : 3.1835 ≤ occupation x + 0.44*(occ x 0 + occ x 1)) :
    CPair.wt (CPair.coeff x) < 109/90 := by
  have v0 : 0 ≤ Vout x := Real.sqrt_nonneg _
  have vb : Vout x ≤ 0.713 := by
    obtain ⟨hl,_,_,_,q,_⟩ := four x hx unit
    have h := pow_le_pow_left₀ (sub_nonneg.mpr hl) (sub_le_sub_left low 4) 2
    apply le_of_sq_le_sq _ (by norm_num)
    linarith only [q,h,sq_nonneg (Yout x)]
  rcases le_or_gt (Vout x) 0.075 with h0|h0
  · exact piece0 x hx unit low hi mixed v0 h0
  rcases le_or_gt (Vout x) 0.15 with h1|h1
  · exact piece1 x hx unit low hi mixed h0.le h1
  rcases le_or_gt (Vout x) 0.24 with h2|h2
  · exact piece2 x hx unit low hi mixed h1.le h2
  rcases le_or_gt (Vout x) 0.34 with h3|h3
  · exact piece3 x hx unit low hi mixed h2.le h3
  rcases le_or_gt (Vout x) 0.43 with h4|h4
  · exact piece4 x hx unit low hi mixed h3.le h4
  rcases le_or_gt (Vout x) 0.48 with h5|h5
  · exact piece5 x hx unit low hi mixed h4.le h5
  rcases le_or_gt (Vout x) 0.515 with h6|h6
  · exact piece6 x hx unit low hi mixed h5.le h6
  rcases le_or_gt (Vout x) 0.55 with h7|h7
  · exact piece7 x hx unit low hi mixed h6.le h7
  rcases le_or_gt (Vout x) 0.59 with h8|h8
  · exact piece8 x hx unit low hi mixed h7.le h8
  rcases le_or_gt (Vout x) 0.65 with h9|h9
  · exact piece9 x hx unit low hi mixed h8.le h9
  exact piece10 x hx unit low hi mixed h9.le vb

end Proj90.Adapt
#print axioms Proj90.Adapt.piece0
#print axioms Proj90.Adapt.piece1
#print axioms Proj90.Adapt.piece2
#print axioms Proj90.Adapt.piece3
#print axioms Proj90.Adapt.piece4
#print axioms Proj90.Adapt.piece5
#print axioms Proj90.Adapt.piece6
#print axioms Proj90.Adapt.piece7
#print axioms Proj90.Adapt.piece8
#print axioms Proj90.Adapt.piece9
#print axioms Proj90.Adapt.piece10
#print axioms Proj90.Adapt.contrast
