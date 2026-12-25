import Proj90.ContrastB
import Proj90.HighB

/- Recalculated and adapted from the earlier 90.7 certificate. -/
noncomputable section
namespace Seven
open Fock16 Purity16 FourCut Proj91 Proj90 Proj90.Adapt
open CPair (occ)
set_option maxHeartbeats 9600000
set_option maxRecDepth 20000

def globalScore (E l h t L v : ℝ) :=
  (E-l*L-h*(2*((3.1835-L)*(25/11))-L)-t*v)^2 + v^2/2 + (4-L)^2/8
def globalCap : ℝ := 1.21104 - 0.000001

lemma globalAcrossl {E l h t L v : ℝ} (low : 2.5745 ≤ L) (hi : L ≤ 2.59710)
    (a : globalScore E l h t 2.5745 v ≤ globalCap) (b : globalScore E l h t 2.59710 v ≤ globalCap) :
    globalScore E l h t L v ≤ globalCap := by
  unfold globalScore at *
  have den := mul_nonneg (sub_nonneg.mpr low) (sub_nonneg.mpr hi)
  linarith only [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr hi),
    mul_le_mul_of_nonneg_left b (sub_nonneg.mpr low),
    mul_nonneg den (sq_nonneg (l-h*(50/11+1))),den]

lemma globalAcrossv {E l h t L v a b : ℝ} (ab : a < b) (va : a ≤ v) (vb : v ≤ b)
    (p : globalScore E l h t L a ≤ globalCap) (q : globalScore E l h t L b ≤ globalCap) :
    globalScore E l h t L v ≤ globalCap := by
  unfold globalScore at *
  apply le_of_mul_le_mul_left _ (sub_pos.mpr ab)
  linarith only [mul_le_mul_of_nonneg_left p (sub_nonneg.mpr vb),
    mul_le_mul_of_nonneg_left q (sub_nonneg.mpr va),
    mul_nonneg (mul_nonneg (sub_nonneg.mpr ab.le) (show 0 ≤ t^2+1/2 by positivity))
      (mul_nonneg (sub_nonneg.mpr va) (sub_nonneg.mpr vb))]

theorem globalCorners (x : Space) (hx : grade 4 x) (unit : ‖x‖^2 = 1)
    (low : 2.5745 ≤ occupation x) (hi : occupation x ≤ 2.59710)
    (mixed : 3.1835 ≤ occupation x + 0.44*(occ x 0 + occ x 1))
    (E l h t a b : ℝ) (hp : 0 ≤ h) (ab : a < b) (va : a ≤ Vout x) (vb : Vout x ≤ b)
    (line : M x + t*Vout x ≤ E-l*occupation x-h*(2*(occ x 0+occ x 1)-occupation x))
    (p : globalScore E l h t 2.5745 a ≤ globalCap) (q : globalScore E l h t 2.59710 a ≤ globalCap)
    (r : globalScore E l h t 2.5745 b ≤ globalCap) (s : globalScore E l h t 2.59710 b ≤ globalCap) :
    CPair.wt (CPair.coeff x) < 1.21104 := by
  have pm : M x ≤ E-l*occupation x-h*(2*((3.1835-occupation x)*(25/11))-occupation x)-t*Vout x := by
    linarith only [line,mul_le_mul_of_nonneg_left mixed hp]
  have m0 : 0 ≤ M x := norm_nonneg _
  have bound := globalAcrossv ab va vb (globalAcrossl low hi p q) (globalAcrossl low hi r s)
  obtain ⟨_,_,_,w,j,_⟩ := four x hx unit
  unfold globalScore globalCap at bound
  linarith only [w,j,bound,pow_le_pow_left₀ m0 pm 2]

theorem globalPiece0 (x : Space) (hx : grade 4 x) (unit : ‖x‖^2 = 1)
    (low : 2.5745 ≤ occupation x) (hi : occupation x ≤ 2.59710)
    (mixed : 3.1835 ≤ occupation x + 0.44*(occ x 0 + occ x 1))
    (va : 0 ≤ Vout x) (vb : Vout x ≤ 0.075) : CPair.wt (CPair.coeff x) < 1.21104 := by
  apply globalCorners x hx unit low hi mixed 1.77206269 0.30178939 0.08693873 (0.01991232*0.96320566) _ _ (by norm_num)
    (by norm_num) va vb
  · apply tilt x hx unit (1.77206269-4*0.30178939) (0.84024302+0.01991232^2/1.77206269) 1.15543506
      1.44472702 1.77206269 0.01991232 0.84024302 0.32599296 0.0015574 0.00162902 0.96320566 0.30178939 0.08693873
      <;> first | exact anchor0 | norm_num [fit,fees]
  all_goals norm_num [globalScore,globalCap]

theorem globalPiece1 (x : Space) (hx : grade 4 x) (unit : ‖x‖^2 = 1)
    (low : 2.5745 ≤ occupation x) (hi : occupation x ≤ 2.59710)
    (mixed : 3.1835 ≤ occupation x + 0.44*(occ x 0 + occ x 1))
    (va : 0.075 ≤ Vout x) (vb : Vout x ≤ 0.15) : CPair.wt (CPair.coeff x) < 1.21104 := by
  apply globalCorners x hx unit low hi mixed 1.78189624 0.30446375 0.08746867 (0.05991925*0.96311603) _ _ (by norm_num)
    (by norm_num) va vb
  · apply tilt x hx unit (1.78189624-4*0.30446375) (0.83998881+0.05991925^2/1.78189624) 1.15977587
      1.45159054 1.78189624 0.05991925 0.83998881 0.32220013 0.01375083 0.01405704 0.96311603 0.30446375 0.08746867
      <;> first | exact anchor1 | norm_num [fit,fees]
  all_goals norm_num [globalScore,globalCap]

theorem globalPiece2 (x : Space) (hx : grade 4 x) (unit : ‖x‖^2 = 1)
    (low : 2.5745 ≤ occupation x) (hi : occupation x ≤ 2.59710)
    (mixed : 3.1835 ≤ occupation x + 0.44*(occ x 0 + occ x 1))
    (va : 0.15 ≤ Vout x) (vb : Vout x ≤ 0.24) : CPair.wt (CPair.coeff x) < 1.21104 := by
  apply globalCorners x hx unit low hi mixed 1.80530367 0.31097302 0.0887868 (0.10460411*0.96288041) _ _ (by norm_num)
    (by norm_num) va vb
  · apply tilt x hx unit (1.80530367-4*0.31097302) (0.83911758+0.10460411^2/1.80530367) 1.1698376
      1.46776941 1.80530367 0.10460411 0.83911758 0.31188916 0.03963909 0.03834559 0.96288041 0.31097302 0.0887868
      <;> first | exact anchor2 | norm_num [fit,fees]
  all_goals norm_num [globalScore,globalCap]

theorem globalPiece3 (x : Space) (hx : grade 4 x) (unit : ‖x‖^2 = 1)
    (low : 2.5745 ≤ occupation x) (hi : occupation x ≤ 2.59710)
    (mixed : 3.1835 ≤ occupation x + 0.44*(occ x 0 + occ x 1))
    (va : 0.24 ≤ Vout x) (vb : Vout x ≤ 0.34) : CPair.wt (CPair.coeff x) < 1.21104 := by
  apply globalCorners x hx unit low hi mixed 1.85274015 0.32446933 0.091527 (0.15761975*0.96237499) _ _ (by norm_num)
    (by norm_num) va vb
  · apply tilt x hx unit (1.85274015-4*0.32446933) (0.83720003+0.15761975^2/1.85274015) 1.18962071
      1.50020103 1.85274015 0.15761975 0.83720003 0.29092202 0.08125767 0.0703366 0.96237499 0.32446933 0.091527
      <;> first | exact anchor3 | norm_num [fit,fees]
  all_goals norm_num [globalScore,globalCap]

theorem globalPiece4 (x : Space) (hx : grade 4 x) (unit : ‖x‖^2 = 1)
    (low : 2.5745 ≤ occupation x) (hi : occupation x ≤ 2.59710)
    (mixed : 3.1835 ≤ occupation x + 0.44*(occ x 0 + occ x 1))
    (va : 0.34 ≤ Vout x) (vb : Vout x ≤ 0.43) : CPair.wt (CPair.coeff x) < 1.21104 := by
  apply globalCorners x hx unit low hi mixed 1.92352756 0.34515671 0.08848762 (0.21253344*0.96448414) _ _ (by norm_num)
    (by norm_num) va vb
  · apply tilt x hx unit (1.92352756-4*0.34515671) (0.83605707+0.21253344^2/1.92352756) 1.22027523
      1.55056116 1.92352756 0.21253344 0.83605707 0.24395577 0.12743081 0.08801916 0.96448414 0.34515671 0.08848762
      <;> first | exact anchor4 | norm_num [fit,fees]
  all_goals norm_num [globalScore,globalCap]

theorem globalPiece5 (x : Space) (hx : grade 4 x) (unit : ‖x‖^2 = 1)
    (low : 2.5745 ≤ occupation x) (hi : occupation x ≤ 2.59710)
    (mixed : 3.1835 ≤ occupation x + 0.44*(occ x 0 + occ x 1))
    (va : 0.43 ≤ Vout x) (vb : Vout x ≤ 0.48) : CPair.wt (CPair.coeff x) < 1.21104 := by
  apply globalCorners x hx unit low hi mixed 1.98347893 0.36341711 0.06421586 (0.25231173*0.97466785) _ _ (by norm_num)
    (by norm_num) va vb
  · apply tilt x hx unit (1.98347893-4*0.36341711) (0.84056893+0.25231173^2/1.98347893) 1.24997203
      1.60002574 1.98347893 0.25231173 0.84056893 0.14787985 0.15513682 0.06440017 0.97466785 0.36341711 0.06421586
      <;> first | exact anchor5 | norm_num [fit,fees]
  all_goals norm_num [globalScore,globalCap]

theorem globalPiece6 (x : Space) (hx : grade 4 x) (unit : ‖x‖^2 = 1)
    (low : 2.5745 ≤ occupation x) (hi : occupation x ≤ 2.59710)
    (mixed : 3.1835 ≤ occupation x + 0.44*(occ x 0 + occ x 1))
    (va : 0.48 ≤ Vout x) (vb : Vout x ≤ 0.515) : CPair.wt (CPair.coeff x) < 1.21104 := by
  apply globalCorners x hx unit low hi mixed 2.02960692 0.37784738 0.0487378 (0.27605329*0.98100933) _ _ (by norm_num)
    (by norm_num) va vb
  · apply tilt x hx unit (2.02960692-4*0.37784738) (0.84290322+0.27605329^2/2.02960692) 1.27014357
      1.63652343 2.02960692 0.27605329 0.84290322 0.06395014 0.16928987 0.03100008 0.98100933 0.37784738 0.0487378
      <;> first | exact anchor6 | norm_num [fit,fees]
  all_goals norm_num [globalScore,globalCap]

theorem globalPiece7 (x : Space) (hx : grade 4 x) (unit : ‖x‖^2 = 1)
    (low : 2.5745 ≤ occupation x) (hi : occupation x ≤ 2.59710)
    (mixed : 3.1835 ≤ occupation x + 0.44*(occ x 0 + occ x 1))
    (va : 0.515 ≤ Vout x) (vb : Vout x ≤ 0.55) : CPair.wt (CPair.coeff x) < 1.21104 := by
  apply globalCorners x hx unit low hi mixed 2.07720281 0.39235188 0.037442 (0.29920606*0.98560131) _ _ (by norm_num)
    (by norm_num) va vb
  · apply tilt x hx unit (2.07720281-4*0.39235188) (0.84499739+0.29920606^2/2.07720281) 1.2903136
      1.67305246 2.07720281 0.29920606 0.84499739 0.00598592 0.18284558 0.00310569 0.98560131 0.39235188 0.037442
      <;> first | exact anchor7 | norm_num [fit,fees]
  all_goals norm_num [globalScore,globalCap]

theorem globalPiece8 (x : Space) (hx : grade 4 x) (unit : ‖x‖^2 = 1)
    (low : 2.5745 ≤ occupation x) (hi : occupation x ≤ 2.59710)
    (mixed : 3.1835 ≤ occupation x + 0.44*(occ x 0 + occ x 1))
    (va : 0.55 ≤ Vout x) (vb : Vout x ≤ 0.59) : CPair.wt (CPair.coeff x) < 1.21104 := by
  apply globalCorners x hx unit low hi mixed 2.12283739 0.40556982 0.02691109 (0.32305787*0.98978555) _ _ (by norm_num)
    (by norm_num) va vb
  · apply tilt x hx unit (2.12283739-4*0.40556982) (0.84829362+0.32305787^2/2.12283739) 1.31057679
      1.70872897 2.12283739 0.32305787 0.84829362 0.00041309 0.19695792 0.00021326 0.98978555 0.40556982 0.02691109
      <;> first | exact anchor8 | norm_num [fit,fees]
  all_goals norm_num [globalScore,globalCap]

theorem globalPiece9 (x : Space) (hx : grade 4 x) (unit : ‖x‖^2 = 1)
    (low : 2.5745 ≤ occupation x) (hi : occupation x ≤ 2.59710)
    (mixed : 3.1835 ≤ occupation x + 0.44*(occ x 0 + occ x 1))
    (va : 0.59 ≤ Vout x) (vb : Vout x ≤ 0.65) : CPair.wt (CPair.coeff x) < 1.21104 := by
  apply globalCorners x hx unit low hi mixed 2.32127149 0.46149632 0.0 (0.42137224*1.0) _ _ (by norm_num)
    (by norm_num) va vb
  · apply tilt x hx unit (2.32127149-4*0.46149632) (0.86029229+0.42137224^2/2.32127149) 1.39827883
      1.85977515 2.32127149 0.42137224 0.86029229 0.00197545 0.25460251 0.00097248 1.0 0.46149632 0.0
      <;> first | exact anchor9 | norm_num [fit,fees]
  all_goals norm_num [globalScore,globalCap]

theorem globalPiece10 (x : Space) (hx : grade 4 x) (unit : ‖x‖^2 = 1)
    (low : 2.5745 ≤ occupation x) (hi : occupation x ≤ 2.59710)
    (mixed : 3.1835 ≤ occupation x + 0.44*(occ x 0 + occ x 1))
    (va : 0.65 ≤ Vout x) (vb : Vout x ≤ 0.713) : CPair.wt (CPair.coeff x) < 1.21104 := by
  apply globalCorners x hx unit low hi mixed 2.81566098 0.59301074 0.0 (0.6574521*1.0) _ _ (by norm_num)
    (by norm_num) va vb
  · apply tilt x hx unit (2.81566098-4*0.59301074) (0.88311478+0.6574521^2/2.81566098) 1.62963948
      2.22265022 2.81566098 0.6574521 0.88311478 0.0111739 0.39644633 0.00516527 1.0 0.59301074 0.0
      <;> first | exact anchor10 | norm_num [fit,fees]
  all_goals norm_num [globalScore,globalCap]

theorem globalContrast (x : Space) (hx : grade 4 x) (unit : ‖x‖^2 = 1)
    (low : 2.5745 ≤ occupation x) (hi : occupation x ≤ 2.59710)
    (mixed : 3.1835 ≤ occupation x + 0.44*(occ x 0 + occ x 1)) :
    CPair.wt (CPair.coeff x) < 1.21104 := by
  have v0 : 0 ≤ Vout x := Real.sqrt_nonneg _
  have vb : Vout x ≤ 0.713 := by
    obtain ⟨hl,_,_,_,q,_⟩ := four x hx unit
    have h := pow_le_pow_left₀ (sub_nonneg.mpr hl) (sub_le_sub_left low 4) 2
    apply le_of_sq_le_sq _ (by norm_num)
    linarith only [q,h,sq_nonneg (Yout x)]
  rcases le_or_gt (Vout x) 0.075 with h0|h0
  · exact globalPiece0 x hx unit low hi mixed v0 h0
  rcases le_or_gt (Vout x) 0.15 with h1|h1
  · exact globalPiece1 x hx unit low hi mixed h0.le h1
  rcases le_or_gt (Vout x) 0.24 with h2|h2
  · exact globalPiece2 x hx unit low hi mixed h1.le h2
  rcases le_or_gt (Vout x) 0.34 with h3|h3
  · exact globalPiece3 x hx unit low hi mixed h2.le h3
  rcases le_or_gt (Vout x) 0.43 with h4|h4
  · exact globalPiece4 x hx unit low hi mixed h3.le h4
  rcases le_or_gt (Vout x) 0.48 with h5|h5
  · exact globalPiece5 x hx unit low hi mixed h4.le h5
  rcases le_or_gt (Vout x) 0.515 with h6|h6
  · exact globalPiece6 x hx unit low hi mixed h5.le h6
  rcases le_or_gt (Vout x) 0.55 with h7|h7
  · exact globalPiece7 x hx unit low hi mixed h6.le h7
  rcases le_or_gt (Vout x) 0.59 with h8|h8
  · exact globalPiece8 x hx unit low hi mixed h7.le h8
  rcases le_or_gt (Vout x) 0.65 with h9|h9
  · exact globalPiece9 x hx unit low hi mixed h8.le h9
  exact globalPiece10 x hx unit low hi mixed h9.le vb

lemma globalHstrip {m v x D l τ a b : ℝ} (m0 : 0 ≤ m)
    (lo : 2.59710 ≤ x) (line : m+τ*v ≤ D-l*x) (va : a ≤ v) (vb : v ≤ b)
    (ab : a < b) (lp : 0 ≤ l)
    (p : (D-l*2.59710-τ*a)^2+a^2/2+(4-2.59710)^2/8 ≤ 1.21104-0.0000001)
    (q : (D-l*2.59710-τ*b)^2+b^2/2+(4-2.59710)^2/8 ≤ 1.21104-0.0000001) :
    m^2+v^2/2+(4-2.59710)^2/8 < 1.21104 := by
  have pm : m ≤ D-l*2.59710-τ*v := by linarith only [line,mul_le_mul_of_nonneg_left lo lp]
  have c : (D-l*2.59710-τ*v)^2+v^2/2+(4-2.59710)^2/8 ≤ 1.21104-0.0000001 := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr ab)
    linarith only [mul_le_mul_of_nonneg_left p (sub_nonneg.mpr vb),
      mul_le_mul_of_nonneg_left q (sub_nonneg.mpr va),
      mul_nonneg (mul_nonneg (sub_nonneg.mpr ab.le) (show 0 ≤ τ^2+1/2 by positivity))
        (mul_nonneg (sub_nonneg.mpr va) (sub_nonneg.mpr vb))]
  linarith only [c,pow_le_pow_left₀ m0 pm 2]

theorem globalHigh (x : Space) (hx : grade 4 x) (unit : ‖x‖^2 = 1)
    (lo : 2.59710 ≤ occupation x) : CPair.wt (CPair.coeff x) < 1.21104 := by
  obtain ⟨hl,_,_,w,q,_,mz⟩ := four x hx unit
  have d := BFProj.coupled x hx unit
  have h6 := pow_le_pow_left₀ (show 0 ≤ 6-occupation x by linarith only [hl])
    (sub_le_sub_left lo 6) 2
  have h4 := pow_le_pow_left₀ (sub_nonneg.mpr hl) (sub_le_sub_left lo 4) 2
  have v0 : 0 ≤ Vout x := Real.sqrt_nonneg _
  have vb : Vout x ≤ 0.72 := by
    apply le_of_sq_le_sq _ (by norm_num)
    linarith only [q,h4,sq_nonneg (Yout x)]
  have m0 : 0 ≤ M x := norm_nonneg _
  suffices M x ^2+Vout x ^2/2+(4-2.59710)^2/8 < 1.21104 by
    linarith only [this,w,q,h4]
  rcases le_or_gt (Vout x) 0.007 with h0|h0
  · linarith only [mz,h6,pow_le_pow_left₀ v0 h0 2]
  rcases le_or_gt (Vout x) 0.018 with h1|h1
  · apply globalHstrip m0 lo (add0 _ _ _ d) h0.le h1 <;> norm_num
  rcases le_or_gt (Vout x) 0.032 with h2|h2
  · apply globalHstrip m0 lo (add1 _ _ _ d) h1.le h2 <;> norm_num
  rcases le_or_gt (Vout x) 0.057 with h3|h3
  · apply globalHstrip m0 lo (line0 _ _ _ d) h2.le h3 <;> norm_num
  rcases le_or_gt (Vout x) 0.091 with h4|h4
  · apply globalHstrip m0 lo (add2 _ _ _ d) h3.le h4 <;> norm_num
  rcases le_or_gt (Vout x) 0.128 with h5|h5
  · apply globalHstrip m0 lo (line1 _ _ _ d) h4.le h5 <;> norm_num
  rcases le_or_gt (Vout x) 0.228 with h6|h6
  · apply globalHstrip m0 lo (line2 _ _ _ d) h5.le h6 <;> norm_num
  rcases le_or_gt (Vout x) 0.427 with h7|h7
  · apply globalHstrip m0 lo (line3 _ _ _ d) h6.le h7 <;> norm_num
  apply globalHstrip m0 lo (line4 _ _ _ d) h7.le vb <;> norm_num

end Seven
#check Seven.globalAcrossl
#print axioms Seven.globalAcrossl
#check Seven.globalAcrossv
#print axioms Seven.globalAcrossv
#check Seven.globalCorners
#print axioms Seven.globalCorners
#check Seven.globalPiece0
#print axioms Seven.globalPiece0
#check Seven.globalPiece1
#print axioms Seven.globalPiece1
#check Seven.globalPiece2
#print axioms Seven.globalPiece2
#check Seven.globalPiece3
#print axioms Seven.globalPiece3
#check Seven.globalPiece4
#print axioms Seven.globalPiece4
#check Seven.globalPiece5
#print axioms Seven.globalPiece5
#check Seven.globalPiece6
#print axioms Seven.globalPiece6
#check Seven.globalPiece7
#print axioms Seven.globalPiece7
#check Seven.globalPiece8
#print axioms Seven.globalPiece8
#check Seven.globalPiece9
#print axioms Seven.globalPiece9
#check Seven.globalPiece10
#print axioms Seven.globalPiece10
#check Seven.globalContrast
#print axioms Seven.globalContrast
#check Seven.globalHstrip
#print axioms Seven.globalHstrip
#check Seven.globalHigh
#print axioms Seven.globalHigh
