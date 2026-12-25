import TLaws

noncomputable section
namespace FT
set_option maxHeartbeats 26000000
set_option maxRecDepth 9000
open Paper16 Connect

def realG (x : Fin 210 → ℝ) : ℝ :=
  form0 (x 0) (x 13) (x 22) (x 27) (x 140) (x 149) (x 154) (x 195) (x 200) (x 209) +
  form1 (x 1) (x 8) (x 159) (x 164) (x 185) (x 190) +
  form2 (x 2) (x 7) (x 165) (x 170) (x 179) (x 184) +
  form1 (x 3) (x 10) (x 155) (x 173) (x 176) (x 194) +
  form2 (x 4) (x 9) (x 156) (x 174) (x 175) (x 193) +
  form1 (x 5) (x 12) (x 157) (x 171) (x 178) (x 192) +
  form2 (x 6) (x 11) (x 158) (x 172) (x 177) (x 191) +
  form3 (x 14) (x 19) (x 141) (x 146) (x 203) (x 208) +
  form4 (x 15) (x 18) (x 142) (x 145) (x 204) (x 207) +
  form3 (x 16) (x 21) (x 143) (x 148) (x 201) (x 206) +
  form4 (x 17) (x 20) (x 144) (x 147) (x 202) (x 205) +
  form3 (x 23) (x 26) (x 150) (x 153) (x 196) (x 199) +
  form4 (x 24) (x 25) (x 151) (x 152) (x 197) (x 198) +
  form5 (x 28) (x 68) (x 73) (x 85) (x 130) (x 135) +
  form6 (x 29) (x 74) (x 79) (x 84) (x 124) (x 129) +
  form5 (x 30) (x 64) (x 82) (x 87) (x 121) (x 139) +
  form6 (x 31) (x 65) (x 83) (x 86) (x 120) (x 138) +
  form5 (x 32) (x 66) (x 80) (x 89) (x 123) (x 137) +
  form6 (x 33) (x 67) (x 81) (x 88) (x 122) (x 136) +
  form7 (x 34) (x 43) (x 48) (x 105) (x 114) (x 119) +
  form8 (x 35) (x 111) +
  form9 (x 36) (x 110) +
  form8 (x 37) (x 113) +
  form9 (x 38) (x 112) +
  form9 (x 39) (x 107) +
  form8 (x 40) (x 106) +
  form9 (x 41) (x 109) +
  form8 (x 42) (x 108) +
  form8 (x 44) (x 118) +
  form9 (x 45) (x 117) +
  form9 (x 46) (x 116) +
  form8 (x 47) (x 115) +
  form10 (x 49) (x 58) (x 63) (x 90) (x 99) (x 104) +
  form9 (x 50) (x 96) +
  form8 (x 51) (x 95) +
  form9 (x 52) (x 98) +
  form8 (x 53) (x 97) +
  form8 (x 54) (x 92) +
  form9 (x 55) (x 91) +
  form8 (x 56) (x 94) +
  form9 (x 57) (x 93) +
  form9 (x 59) (x 103) +
  form8 (x 60) (x 102) +
  form8 (x 61) (x 101) +
  form9 (x 62) (x 100) +
  form11 (x 69) (x 134) +
  form12 (x 70) (x 133) +
  form12 (x 71) (x 132) +
  form11 (x 72) (x 131) +
  form12 (x 75) (x 128) +
  form11 (x 76) (x 127) +
  form11 (x 77) (x 126) +
  form12 (x 78) (x 125) +
  form11 (x 160) (x 189) +
  form12 (x 161) (x 188) +
  form12 (x 162) (x 187) +
  form11 (x 163) (x 186) +
  form12 (x 166) (x 183) +
  form11 (x 167) (x 182) +
  form11 (x 168) (x 181) +
  form12 (x 169) (x 180)

def realGIndices : List Nat := [0, 13, 22, 27, 140, 149, 154, 195, 200, 209, 1, 8, 159, 164, 185, 190, 2, 7, 165, 170, 179, 184, 3, 10, 155, 173, 176, 194, 4, 9, 156, 174, 175, 193, 5, 12, 157, 171, 178, 192, 6, 11, 158, 172, 177, 191, 14, 19, 141, 146, 203, 208, 15, 18, 142, 145, 204, 207, 16, 21, 143, 148, 201, 206, 17, 20, 144, 147, 202, 205, 23, 26, 150, 153, 196, 199, 24, 25, 151, 152, 197, 198, 28, 68, 73, 85, 130, 135, 29, 74, 79, 84, 124, 129, 30, 64, 82, 87, 121, 139, 31, 65, 83, 86, 120, 138, 32, 66, 80, 89, 123, 137, 33, 67, 81, 88, 122, 136, 34, 43, 48, 105, 114, 119, 35, 111, 36, 110, 37, 113, 38, 112, 39, 107, 40, 106, 41, 109, 42, 108, 44, 118, 45, 117, 46, 116, 47, 115, 49, 58, 63, 90, 99, 104, 50, 96, 51, 95, 52, 98, 53, 97, 54, 92, 55, 91, 56, 94, 57, 93, 59, 103, 60, 102, 61, 101, 62, 100, 69, 134, 70, 133, 71, 132, 72, 131, 75, 128, 76, 127, 77, 126, 78, 125, 160, 189, 161, 188, 162, 187, 163, 186, 166, 183, 167, 182, 168, 181, 169, 180]
theorem realG_all : realGIndices.Perm (List.range 210) := by decide +kernel

theorem realG_psd (x : Fin 210 → ℝ) : 0 ≤ realG x := by
  unfold realG
  refine add_nonneg ?_ (form12_psd (x 169) (x 180))
  refine add_nonneg ?_ (form11_psd (x 168) (x 181))
  refine add_nonneg ?_ (form11_psd (x 167) (x 182))
  refine add_nonneg ?_ (form12_psd (x 166) (x 183))
  refine add_nonneg ?_ (form11_psd (x 163) (x 186))
  refine add_nonneg ?_ (form12_psd (x 162) (x 187))
  refine add_nonneg ?_ (form12_psd (x 161) (x 188))
  refine add_nonneg ?_ (form11_psd (x 160) (x 189))
  refine add_nonneg ?_ (form12_psd (x 78) (x 125))
  refine add_nonneg ?_ (form11_psd (x 77) (x 126))
  refine add_nonneg ?_ (form11_psd (x 76) (x 127))
  refine add_nonneg ?_ (form12_psd (x 75) (x 128))
  refine add_nonneg ?_ (form11_psd (x 72) (x 131))
  refine add_nonneg ?_ (form12_psd (x 71) (x 132))
  refine add_nonneg ?_ (form12_psd (x 70) (x 133))
  refine add_nonneg ?_ (form11_psd (x 69) (x 134))
  refine add_nonneg ?_ (form9_psd (x 62) (x 100))
  refine add_nonneg ?_ (form8_psd (x 61) (x 101))
  refine add_nonneg ?_ (form8_psd (x 60) (x 102))
  refine add_nonneg ?_ (form9_psd (x 59) (x 103))
  refine add_nonneg ?_ (form9_psd (x 57) (x 93))
  refine add_nonneg ?_ (form8_psd (x 56) (x 94))
  refine add_nonneg ?_ (form9_psd (x 55) (x 91))
  refine add_nonneg ?_ (form8_psd (x 54) (x 92))
  refine add_nonneg ?_ (form8_psd (x 53) (x 97))
  refine add_nonneg ?_ (form9_psd (x 52) (x 98))
  refine add_nonneg ?_ (form8_psd (x 51) (x 95))
  refine add_nonneg ?_ (form9_psd (x 50) (x 96))
  refine add_nonneg ?_ (form10_psd (x 49) (x 58) (x 63) (x 90) (x 99) (x 104))
  refine add_nonneg ?_ (form8_psd (x 47) (x 115))
  refine add_nonneg ?_ (form9_psd (x 46) (x 116))
  refine add_nonneg ?_ (form9_psd (x 45) (x 117))
  refine add_nonneg ?_ (form8_psd (x 44) (x 118))
  refine add_nonneg ?_ (form8_psd (x 42) (x 108))
  refine add_nonneg ?_ (form9_psd (x 41) (x 109))
  refine add_nonneg ?_ (form8_psd (x 40) (x 106))
  refine add_nonneg ?_ (form9_psd (x 39) (x 107))
  refine add_nonneg ?_ (form9_psd (x 38) (x 112))
  refine add_nonneg ?_ (form8_psd (x 37) (x 113))
  refine add_nonneg ?_ (form9_psd (x 36) (x 110))
  refine add_nonneg ?_ (form8_psd (x 35) (x 111))
  refine add_nonneg ?_ (form7_psd (x 34) (x 43) (x 48) (x 105) (x 114) (x 119))
  refine add_nonneg ?_ (form6_psd (x 33) (x 67) (x 81) (x 88) (x 122) (x 136))
  refine add_nonneg ?_ (form5_psd (x 32) (x 66) (x 80) (x 89) (x 123) (x 137))
  refine add_nonneg ?_ (form6_psd (x 31) (x 65) (x 83) (x 86) (x 120) (x 138))
  refine add_nonneg ?_ (form5_psd (x 30) (x 64) (x 82) (x 87) (x 121) (x 139))
  refine add_nonneg ?_ (form6_psd (x 29) (x 74) (x 79) (x 84) (x 124) (x 129))
  refine add_nonneg ?_ (form5_psd (x 28) (x 68) (x 73) (x 85) (x 130) (x 135))
  refine add_nonneg ?_ (form4_psd (x 24) (x 25) (x 151) (x 152) (x 197) (x 198))
  refine add_nonneg ?_ (form3_psd (x 23) (x 26) (x 150) (x 153) (x 196) (x 199))
  refine add_nonneg ?_ (form4_psd (x 17) (x 20) (x 144) (x 147) (x 202) (x 205))
  refine add_nonneg ?_ (form3_psd (x 16) (x 21) (x 143) (x 148) (x 201) (x 206))
  refine add_nonneg ?_ (form4_psd (x 15) (x 18) (x 142) (x 145) (x 204) (x 207))
  refine add_nonneg ?_ (form3_psd (x 14) (x 19) (x 141) (x 146) (x 203) (x 208))
  refine add_nonneg ?_ (form2_psd (x 6) (x 11) (x 158) (x 172) (x 177) (x 191))
  refine add_nonneg ?_ (form1_psd (x 5) (x 12) (x 157) (x 171) (x 178) (x 192))
  refine add_nonneg ?_ (form2_psd (x 4) (x 9) (x 156) (x 174) (x 175) (x 193))
  refine add_nonneg ?_ (form1_psd (x 3) (x 10) (x 155) (x 173) (x 176) (x 194))
  refine add_nonneg ?_ (form2_psd (x 2) (x 7) (x 165) (x 170) (x 179) (x 184))
  refine add_nonneg ?_ (form1_psd (x 1) (x 8) (x 159) (x 164) (x 185) (x 190))
  exact form0_psd (x 0) (x 13) (x 22) (x 27) (x 140) (x 149) (x 154) (x 195) (x 200) (x 209)

theorem realG_reg : Regular (fun x => realG (fun i => realPart i x)) := by
  unfold realG
  refine regular_add ?_ (form12_regular (realPart 169) (realPart 180))
  refine regular_add ?_ (form11_regular (realPart 168) (realPart 181))
  refine regular_add ?_ (form11_regular (realPart 167) (realPart 182))
  refine regular_add ?_ (form12_regular (realPart 166) (realPart 183))
  refine regular_add ?_ (form11_regular (realPart 163) (realPart 186))
  refine regular_add ?_ (form12_regular (realPart 162) (realPart 187))
  refine regular_add ?_ (form12_regular (realPart 161) (realPart 188))
  refine regular_add ?_ (form11_regular (realPart 160) (realPart 189))
  refine regular_add ?_ (form12_regular (realPart 78) (realPart 125))
  refine regular_add ?_ (form11_regular (realPart 77) (realPart 126))
  refine regular_add ?_ (form11_regular (realPart 76) (realPart 127))
  refine regular_add ?_ (form12_regular (realPart 75) (realPart 128))
  refine regular_add ?_ (form11_regular (realPart 72) (realPart 131))
  refine regular_add ?_ (form12_regular (realPart 71) (realPart 132))
  refine regular_add ?_ (form12_regular (realPart 70) (realPart 133))
  refine regular_add ?_ (form11_regular (realPart 69) (realPart 134))
  refine regular_add ?_ (form9_regular (realPart 62) (realPart 100))
  refine regular_add ?_ (form8_regular (realPart 61) (realPart 101))
  refine regular_add ?_ (form8_regular (realPart 60) (realPart 102))
  refine regular_add ?_ (form9_regular (realPart 59) (realPart 103))
  refine regular_add ?_ (form9_regular (realPart 57) (realPart 93))
  refine regular_add ?_ (form8_regular (realPart 56) (realPart 94))
  refine regular_add ?_ (form9_regular (realPart 55) (realPart 91))
  refine regular_add ?_ (form8_regular (realPart 54) (realPart 92))
  refine regular_add ?_ (form8_regular (realPart 53) (realPart 97))
  refine regular_add ?_ (form9_regular (realPart 52) (realPart 98))
  refine regular_add ?_ (form8_regular (realPart 51) (realPart 95))
  refine regular_add ?_ (form9_regular (realPart 50) (realPart 96))
  refine regular_add ?_ (form10_regular (realPart 49) (realPart 58) (realPart 63) (realPart 90) (realPart 99) (realPart 104))
  refine regular_add ?_ (form8_regular (realPart 47) (realPart 115))
  refine regular_add ?_ (form9_regular (realPart 46) (realPart 116))
  refine regular_add ?_ (form9_regular (realPart 45) (realPart 117))
  refine regular_add ?_ (form8_regular (realPart 44) (realPart 118))
  refine regular_add ?_ (form8_regular (realPart 42) (realPart 108))
  refine regular_add ?_ (form9_regular (realPart 41) (realPart 109))
  refine regular_add ?_ (form8_regular (realPart 40) (realPart 106))
  refine regular_add ?_ (form9_regular (realPart 39) (realPart 107))
  refine regular_add ?_ (form9_regular (realPart 38) (realPart 112))
  refine regular_add ?_ (form8_regular (realPart 37) (realPart 113))
  refine regular_add ?_ (form9_regular (realPart 36) (realPart 110))
  refine regular_add ?_ (form8_regular (realPart 35) (realPart 111))
  refine regular_add ?_ (form7_regular (realPart 34) (realPart 43) (realPart 48) (realPart 105) (realPart 114) (realPart 119))
  refine regular_add ?_ (form6_regular (realPart 33) (realPart 67) (realPart 81) (realPart 88) (realPart 122) (realPart 136))
  refine regular_add ?_ (form5_regular (realPart 32) (realPart 66) (realPart 80) (realPart 89) (realPart 123) (realPart 137))
  refine regular_add ?_ (form6_regular (realPart 31) (realPart 65) (realPart 83) (realPart 86) (realPart 120) (realPart 138))
  refine regular_add ?_ (form5_regular (realPart 30) (realPart 64) (realPart 82) (realPart 87) (realPart 121) (realPart 139))
  refine regular_add ?_ (form6_regular (realPart 29) (realPart 74) (realPart 79) (realPart 84) (realPart 124) (realPart 129))
  refine regular_add ?_ (form5_regular (realPart 28) (realPart 68) (realPart 73) (realPart 85) (realPart 130) (realPart 135))
  refine regular_add ?_ (form4_regular (realPart 24) (realPart 25) (realPart 151) (realPart 152) (realPart 197) (realPart 198))
  refine regular_add ?_ (form3_regular (realPart 23) (realPart 26) (realPart 150) (realPart 153) (realPart 196) (realPart 199))
  refine regular_add ?_ (form4_regular (realPart 17) (realPart 20) (realPart 144) (realPart 147) (realPart 202) (realPart 205))
  refine regular_add ?_ (form3_regular (realPart 16) (realPart 21) (realPart 143) (realPart 148) (realPart 201) (realPart 206))
  refine regular_add ?_ (form4_regular (realPart 15) (realPart 18) (realPart 142) (realPart 145) (realPart 204) (realPart 207))
  refine regular_add ?_ (form3_regular (realPart 14) (realPart 19) (realPart 141) (realPart 146) (realPart 203) (realPart 208))
  refine regular_add ?_ (form2_regular (realPart 6) (realPart 11) (realPart 158) (realPart 172) (realPart 177) (realPart 191))
  refine regular_add ?_ (form1_regular (realPart 5) (realPart 12) (realPart 157) (realPart 171) (realPart 178) (realPart 192))
  refine regular_add ?_ (form2_regular (realPart 4) (realPart 9) (realPart 156) (realPart 174) (realPart 175) (realPart 193))
  refine regular_add ?_ (form1_regular (realPart 3) (realPart 10) (realPart 155) (realPart 173) (realPart 176) (realPart 194))
  refine regular_add ?_ (form2_regular (realPart 2) (realPart 7) (realPart 165) (realPart 170) (realPart 179) (realPart 184))
  refine regular_add ?_ (form1_regular (realPart 1) (realPart 8) (realPart 159) (realPart 164) (realPart 185) (realPart 190))
  exact form0_regular (realPart 0) (realPart 13) (realPart 22) (realPart 27) (realPart 140) (realPart 149) (realPart 154) (realPart 195) (realPart 200) (realPart 209)

def imagG (x : Fin 210 → ℝ) : ℝ :=
  form13 (x 0) (x 13) (x 22) (x 27) (x 140) (x 149) (x 154) (x 195) (x 200) (x 209) +
  form2 (x 1) (x 8) (x 159) (x 164) (x 185) (x 190) +
  form1 (x 2) (x 7) (x 165) (x 170) (x 179) (x 184) +
  form2 (x 3) (x 10) (x 155) (x 173) (x 176) (x 194) +
  form1 (x 4) (x 9) (x 156) (x 174) (x 175) (x 193) +
  form2 (x 5) (x 12) (x 157) (x 171) (x 178) (x 192) +
  form1 (x 6) (x 11) (x 158) (x 172) (x 177) (x 191) +
  form4 (x 14) (x 19) (x 141) (x 146) (x 203) (x 208) +
  form3 (x 15) (x 18) (x 142) (x 145) (x 204) (x 207) +
  form4 (x 16) (x 21) (x 143) (x 148) (x 201) (x 206) +
  form3 (x 17) (x 20) (x 144) (x 147) (x 202) (x 205) +
  form4 (x 23) (x 26) (x 150) (x 153) (x 196) (x 199) +
  form3 (x 24) (x 25) (x 151) (x 152) (x 197) (x 198) +
  form6 (x 28) (x 68) (x 73) (x 85) (x 130) (x 135) +
  form5 (x 29) (x 74) (x 79) (x 84) (x 124) (x 129) +
  form6 (x 30) (x 64) (x 82) (x 87) (x 121) (x 139) +
  form5 (x 31) (x 65) (x 83) (x 86) (x 120) (x 138) +
  form6 (x 32) (x 66) (x 80) (x 89) (x 123) (x 137) +
  form5 (x 33) (x 67) (x 81) (x 88) (x 122) (x 136) +
  form10 (x 34) (x 43) (x 48) (x 105) (x 114) (x 119) +
  form9 (x 35) (x 111) +
  form8 (x 36) (x 110) +
  form9 (x 37) (x 113) +
  form8 (x 38) (x 112) +
  form8 (x 39) (x 107) +
  form9 (x 40) (x 106) +
  form8 (x 41) (x 109) +
  form9 (x 42) (x 108) +
  form9 (x 44) (x 118) +
  form8 (x 45) (x 117) +
  form8 (x 46) (x 116) +
  form9 (x 47) (x 115) +
  form7 (x 49) (x 58) (x 63) (x 90) (x 99) (x 104) +
  form8 (x 50) (x 96) +
  form9 (x 51) (x 95) +
  form8 (x 52) (x 98) +
  form9 (x 53) (x 97) +
  form9 (x 54) (x 92) +
  form8 (x 55) (x 91) +
  form9 (x 56) (x 94) +
  form8 (x 57) (x 93) +
  form8 (x 59) (x 103) +
  form9 (x 60) (x 102) +
  form9 (x 61) (x 101) +
  form8 (x 62) (x 100) +
  form12 (x 69) (x 134) +
  form11 (x 70) (x 133) +
  form11 (x 71) (x 132) +
  form12 (x 72) (x 131) +
  form11 (x 75) (x 128) +
  form12 (x 76) (x 127) +
  form12 (x 77) (x 126) +
  form11 (x 78) (x 125) +
  form12 (x 160) (x 189) +
  form11 (x 161) (x 188) +
  form11 (x 162) (x 187) +
  form12 (x 163) (x 186) +
  form11 (x 166) (x 183) +
  form12 (x 167) (x 182) +
  form12 (x 168) (x 181) +
  form11 (x 169) (x 180)

def imagGIndices : List Nat := [0, 13, 22, 27, 140, 149, 154, 195, 200, 209, 1, 8, 159, 164, 185, 190, 2, 7, 165, 170, 179, 184, 3, 10, 155, 173, 176, 194, 4, 9, 156, 174, 175, 193, 5, 12, 157, 171, 178, 192, 6, 11, 158, 172, 177, 191, 14, 19, 141, 146, 203, 208, 15, 18, 142, 145, 204, 207, 16, 21, 143, 148, 201, 206, 17, 20, 144, 147, 202, 205, 23, 26, 150, 153, 196, 199, 24, 25, 151, 152, 197, 198, 28, 68, 73, 85, 130, 135, 29, 74, 79, 84, 124, 129, 30, 64, 82, 87, 121, 139, 31, 65, 83, 86, 120, 138, 32, 66, 80, 89, 123, 137, 33, 67, 81, 88, 122, 136, 34, 43, 48, 105, 114, 119, 35, 111, 36, 110, 37, 113, 38, 112, 39, 107, 40, 106, 41, 109, 42, 108, 44, 118, 45, 117, 46, 116, 47, 115, 49, 58, 63, 90, 99, 104, 50, 96, 51, 95, 52, 98, 53, 97, 54, 92, 55, 91, 56, 94, 57, 93, 59, 103, 60, 102, 61, 101, 62, 100, 69, 134, 70, 133, 71, 132, 72, 131, 75, 128, 76, 127, 77, 126, 78, 125, 160, 189, 161, 188, 162, 187, 163, 186, 166, 183, 167, 182, 168, 181, 169, 180]
theorem imagG_all : imagGIndices.Perm (List.range 210) := by decide +kernel

theorem imagG_psd (x : Fin 210 → ℝ) : 0 ≤ imagG x := by
  unfold imagG
  refine add_nonneg ?_ (form11_psd (x 169) (x 180))
  refine add_nonneg ?_ (form12_psd (x 168) (x 181))
  refine add_nonneg ?_ (form12_psd (x 167) (x 182))
  refine add_nonneg ?_ (form11_psd (x 166) (x 183))
  refine add_nonneg ?_ (form12_psd (x 163) (x 186))
  refine add_nonneg ?_ (form11_psd (x 162) (x 187))
  refine add_nonneg ?_ (form11_psd (x 161) (x 188))
  refine add_nonneg ?_ (form12_psd (x 160) (x 189))
  refine add_nonneg ?_ (form11_psd (x 78) (x 125))
  refine add_nonneg ?_ (form12_psd (x 77) (x 126))
  refine add_nonneg ?_ (form12_psd (x 76) (x 127))
  refine add_nonneg ?_ (form11_psd (x 75) (x 128))
  refine add_nonneg ?_ (form12_psd (x 72) (x 131))
  refine add_nonneg ?_ (form11_psd (x 71) (x 132))
  refine add_nonneg ?_ (form11_psd (x 70) (x 133))
  refine add_nonneg ?_ (form12_psd (x 69) (x 134))
  refine add_nonneg ?_ (form8_psd (x 62) (x 100))
  refine add_nonneg ?_ (form9_psd (x 61) (x 101))
  refine add_nonneg ?_ (form9_psd (x 60) (x 102))
  refine add_nonneg ?_ (form8_psd (x 59) (x 103))
  refine add_nonneg ?_ (form8_psd (x 57) (x 93))
  refine add_nonneg ?_ (form9_psd (x 56) (x 94))
  refine add_nonneg ?_ (form8_psd (x 55) (x 91))
  refine add_nonneg ?_ (form9_psd (x 54) (x 92))
  refine add_nonneg ?_ (form9_psd (x 53) (x 97))
  refine add_nonneg ?_ (form8_psd (x 52) (x 98))
  refine add_nonneg ?_ (form9_psd (x 51) (x 95))
  refine add_nonneg ?_ (form8_psd (x 50) (x 96))
  refine add_nonneg ?_ (form7_psd (x 49) (x 58) (x 63) (x 90) (x 99) (x 104))
  refine add_nonneg ?_ (form9_psd (x 47) (x 115))
  refine add_nonneg ?_ (form8_psd (x 46) (x 116))
  refine add_nonneg ?_ (form8_psd (x 45) (x 117))
  refine add_nonneg ?_ (form9_psd (x 44) (x 118))
  refine add_nonneg ?_ (form9_psd (x 42) (x 108))
  refine add_nonneg ?_ (form8_psd (x 41) (x 109))
  refine add_nonneg ?_ (form9_psd (x 40) (x 106))
  refine add_nonneg ?_ (form8_psd (x 39) (x 107))
  refine add_nonneg ?_ (form8_psd (x 38) (x 112))
  refine add_nonneg ?_ (form9_psd (x 37) (x 113))
  refine add_nonneg ?_ (form8_psd (x 36) (x 110))
  refine add_nonneg ?_ (form9_psd (x 35) (x 111))
  refine add_nonneg ?_ (form10_psd (x 34) (x 43) (x 48) (x 105) (x 114) (x 119))
  refine add_nonneg ?_ (form5_psd (x 33) (x 67) (x 81) (x 88) (x 122) (x 136))
  refine add_nonneg ?_ (form6_psd (x 32) (x 66) (x 80) (x 89) (x 123) (x 137))
  refine add_nonneg ?_ (form5_psd (x 31) (x 65) (x 83) (x 86) (x 120) (x 138))
  refine add_nonneg ?_ (form6_psd (x 30) (x 64) (x 82) (x 87) (x 121) (x 139))
  refine add_nonneg ?_ (form5_psd (x 29) (x 74) (x 79) (x 84) (x 124) (x 129))
  refine add_nonneg ?_ (form6_psd (x 28) (x 68) (x 73) (x 85) (x 130) (x 135))
  refine add_nonneg ?_ (form3_psd (x 24) (x 25) (x 151) (x 152) (x 197) (x 198))
  refine add_nonneg ?_ (form4_psd (x 23) (x 26) (x 150) (x 153) (x 196) (x 199))
  refine add_nonneg ?_ (form3_psd (x 17) (x 20) (x 144) (x 147) (x 202) (x 205))
  refine add_nonneg ?_ (form4_psd (x 16) (x 21) (x 143) (x 148) (x 201) (x 206))
  refine add_nonneg ?_ (form3_psd (x 15) (x 18) (x 142) (x 145) (x 204) (x 207))
  refine add_nonneg ?_ (form4_psd (x 14) (x 19) (x 141) (x 146) (x 203) (x 208))
  refine add_nonneg ?_ (form1_psd (x 6) (x 11) (x 158) (x 172) (x 177) (x 191))
  refine add_nonneg ?_ (form2_psd (x 5) (x 12) (x 157) (x 171) (x 178) (x 192))
  refine add_nonneg ?_ (form1_psd (x 4) (x 9) (x 156) (x 174) (x 175) (x 193))
  refine add_nonneg ?_ (form2_psd (x 3) (x 10) (x 155) (x 173) (x 176) (x 194))
  refine add_nonneg ?_ (form1_psd (x 2) (x 7) (x 165) (x 170) (x 179) (x 184))
  refine add_nonneg ?_ (form2_psd (x 1) (x 8) (x 159) (x 164) (x 185) (x 190))
  exact form13_psd (x 0) (x 13) (x 22) (x 27) (x 140) (x 149) (x 154) (x 195) (x 200) (x 209)

theorem imagG_reg : Regular (fun x => imagG (fun i => imagPart i x)) := by
  unfold imagG
  refine regular_add ?_ (form11_regular (imagPart 169) (imagPart 180))
  refine regular_add ?_ (form12_regular (imagPart 168) (imagPart 181))
  refine regular_add ?_ (form12_regular (imagPart 167) (imagPart 182))
  refine regular_add ?_ (form11_regular (imagPart 166) (imagPart 183))
  refine regular_add ?_ (form12_regular (imagPart 163) (imagPart 186))
  refine regular_add ?_ (form11_regular (imagPart 162) (imagPart 187))
  refine regular_add ?_ (form11_regular (imagPart 161) (imagPart 188))
  refine regular_add ?_ (form12_regular (imagPart 160) (imagPart 189))
  refine regular_add ?_ (form11_regular (imagPart 78) (imagPart 125))
  refine regular_add ?_ (form12_regular (imagPart 77) (imagPart 126))
  refine regular_add ?_ (form12_regular (imagPart 76) (imagPart 127))
  refine regular_add ?_ (form11_regular (imagPart 75) (imagPart 128))
  refine regular_add ?_ (form12_regular (imagPart 72) (imagPart 131))
  refine regular_add ?_ (form11_regular (imagPart 71) (imagPart 132))
  refine regular_add ?_ (form11_regular (imagPart 70) (imagPart 133))
  refine regular_add ?_ (form12_regular (imagPart 69) (imagPart 134))
  refine regular_add ?_ (form8_regular (imagPart 62) (imagPart 100))
  refine regular_add ?_ (form9_regular (imagPart 61) (imagPart 101))
  refine regular_add ?_ (form9_regular (imagPart 60) (imagPart 102))
  refine regular_add ?_ (form8_regular (imagPart 59) (imagPart 103))
  refine regular_add ?_ (form8_regular (imagPart 57) (imagPart 93))
  refine regular_add ?_ (form9_regular (imagPart 56) (imagPart 94))
  refine regular_add ?_ (form8_regular (imagPart 55) (imagPart 91))
  refine regular_add ?_ (form9_regular (imagPart 54) (imagPart 92))
  refine regular_add ?_ (form9_regular (imagPart 53) (imagPart 97))
  refine regular_add ?_ (form8_regular (imagPart 52) (imagPart 98))
  refine regular_add ?_ (form9_regular (imagPart 51) (imagPart 95))
  refine regular_add ?_ (form8_regular (imagPart 50) (imagPart 96))
  refine regular_add ?_ (form7_regular (imagPart 49) (imagPart 58) (imagPart 63) (imagPart 90) (imagPart 99) (imagPart 104))
  refine regular_add ?_ (form9_regular (imagPart 47) (imagPart 115))
  refine regular_add ?_ (form8_regular (imagPart 46) (imagPart 116))
  refine regular_add ?_ (form8_regular (imagPart 45) (imagPart 117))
  refine regular_add ?_ (form9_regular (imagPart 44) (imagPart 118))
  refine regular_add ?_ (form9_regular (imagPart 42) (imagPart 108))
  refine regular_add ?_ (form8_regular (imagPart 41) (imagPart 109))
  refine regular_add ?_ (form9_regular (imagPart 40) (imagPart 106))
  refine regular_add ?_ (form8_regular (imagPart 39) (imagPart 107))
  refine regular_add ?_ (form8_regular (imagPart 38) (imagPart 112))
  refine regular_add ?_ (form9_regular (imagPart 37) (imagPart 113))
  refine regular_add ?_ (form8_regular (imagPart 36) (imagPart 110))
  refine regular_add ?_ (form9_regular (imagPart 35) (imagPart 111))
  refine regular_add ?_ (form10_regular (imagPart 34) (imagPart 43) (imagPart 48) (imagPart 105) (imagPart 114) (imagPart 119))
  refine regular_add ?_ (form5_regular (imagPart 33) (imagPart 67) (imagPart 81) (imagPart 88) (imagPart 122) (imagPart 136))
  refine regular_add ?_ (form6_regular (imagPart 32) (imagPart 66) (imagPart 80) (imagPart 89) (imagPart 123) (imagPart 137))
  refine regular_add ?_ (form5_regular (imagPart 31) (imagPart 65) (imagPart 83) (imagPart 86) (imagPart 120) (imagPart 138))
  refine regular_add ?_ (form6_regular (imagPart 30) (imagPart 64) (imagPart 82) (imagPart 87) (imagPart 121) (imagPart 139))
  refine regular_add ?_ (form5_regular (imagPart 29) (imagPart 74) (imagPart 79) (imagPart 84) (imagPart 124) (imagPart 129))
  refine regular_add ?_ (form6_regular (imagPart 28) (imagPart 68) (imagPart 73) (imagPart 85) (imagPart 130) (imagPart 135))
  refine regular_add ?_ (form3_regular (imagPart 24) (imagPart 25) (imagPart 151) (imagPart 152) (imagPart 197) (imagPart 198))
  refine regular_add ?_ (form4_regular (imagPart 23) (imagPart 26) (imagPart 150) (imagPart 153) (imagPart 196) (imagPart 199))
  refine regular_add ?_ (form3_regular (imagPart 17) (imagPart 20) (imagPart 144) (imagPart 147) (imagPart 202) (imagPart 205))
  refine regular_add ?_ (form4_regular (imagPart 16) (imagPart 21) (imagPart 143) (imagPart 148) (imagPart 201) (imagPart 206))
  refine regular_add ?_ (form3_regular (imagPart 15) (imagPart 18) (imagPart 142) (imagPart 145) (imagPart 204) (imagPart 207))
  refine regular_add ?_ (form4_regular (imagPart 14) (imagPart 19) (imagPart 141) (imagPart 146) (imagPart 203) (imagPart 208))
  refine regular_add ?_ (form1_regular (imagPart 6) (imagPart 11) (imagPart 158) (imagPart 172) (imagPart 177) (imagPart 191))
  refine regular_add ?_ (form2_regular (imagPart 5) (imagPart 12) (imagPart 157) (imagPart 171) (imagPart 178) (imagPart 192))
  refine regular_add ?_ (form1_regular (imagPart 4) (imagPart 9) (imagPart 156) (imagPart 174) (imagPart 175) (imagPart 193))
  refine regular_add ?_ (form2_regular (imagPart 3) (imagPart 10) (imagPart 155) (imagPart 173) (imagPart 176) (imagPart 194))
  refine regular_add ?_ (form1_regular (imagPart 2) (imagPart 7) (imagPart 165) (imagPart 170) (imagPart 179) (imagPart 184))
  refine regular_add ?_ (form2_regular (imagPart 1) (imagPart 8) (imagPart 159) (imagPart 164) (imagPart 185) (imagPart 190))
  exact form13_regular (imagPart 0) (imagPart 13) (imagPart 22) (imagPart 27) (imagPart 140) (imagPart 149) (imagPart 154) (imagPart 195) (imagPart 200) (imagPart 209)

def ledger (x : Input) := realG (fun i => (x i).re) + imagG (fun i => (x i).im)

theorem ledger_psd (x : Input) : 0 ≤ ledger x :=
  add_nonneg (realG_psd _) (imagG_psd _)

theorem ledger_regular : Regular ledger := regular_add realG_reg imagG_reg

end FT
#check FT.realG_all
#print axioms FT.realG_all
#check FT.realG_psd
#print axioms FT.realG_psd
#check FT.realG_reg
#print axioms FT.realG_reg
#check FT.imagG_all
#print axioms FT.imagG_all
#check FT.imagG_psd
#print axioms FT.imagG_psd
#check FT.imagG_reg
#print axioms FT.imagG_reg
#check FT.ledger_psd
#print axioms FT.ledger_psd
#check FT.ledger_regular
#print axioms FT.ledger_regular
