import Connect.BlockForms
import Mathlib.Data.Complex.Basic

/- Assemble the two projected quadratic forms on the actual 210 real and
   210 imaginary coordinates. Equality to the projected Hessian formula
   is a separate identification checked in Python, not assumed below. -/
noncomputable section
namespace Connect
set_option maxHeartbeats 5500000
set_option maxRecDepth 5000

def projected_real (x : Fin 210 → ℝ) : ℝ :=
  block0 (x 0) (x 13) (x 22) (x 27) (x 140) (x 149) (x 154) (x 195) (x 200) (x 209) +
  block1 (x 1) (x 8) (x 159) (x 164) (x 185) (x 190) +
  block2 (x 2) (x 7) (x 165) (x 170) (x 179) (x 184) +
  block1 (x 3) (x 10) (x 155) (x 173) (x 176) (x 194) +
  block2 (x 4) (x 9) (x 156) (x 174) (x 175) (x 193) +
  block1 (x 5) (x 12) (x 157) (x 171) (x 178) (x 192) +
  block2 (x 6) (x 11) (x 158) (x 172) (x 177) (x 191) +
  block3 (x 14) (x 19) (x 141) (x 146) (x 203) (x 208) +
  block4 (x 15) (x 18) (x 142) (x 145) (x 204) (x 207) +
  block3 (x 16) (x 21) (x 143) (x 148) (x 201) (x 206) +
  block4 (x 17) (x 20) (x 144) (x 147) (x 202) (x 205) +
  block3 (x 23) (x 26) (x 150) (x 153) (x 196) (x 199) +
  block4 (x 24) (x 25) (x 151) (x 152) (x 197) (x 198) +
  block5 (x 28) (x 68) (x 73) (x 85) (x 130) (x 135) +
  block6 (x 29) (x 74) (x 79) (x 84) (x 124) (x 129) +
  block5 (x 30) (x 64) (x 82) (x 87) (x 121) (x 139) +
  block6 (x 31) (x 65) (x 83) (x 86) (x 120) (x 138) +
  block5 (x 32) (x 66) (x 80) (x 89) (x 123) (x 137) +
  block6 (x 33) (x 67) (x 81) (x 88) (x 122) (x 136) +
  block7 (x 34) (x 43) (x 48) (x 105) (x 114) (x 119) +
  block8 (x 35) (x 111) +
  block9 (x 36) (x 110) +
  block8 (x 37) (x 113) +
  block9 (x 38) (x 112) +
  block9 (x 39) (x 107) +
  block8 (x 40) (x 106) +
  block9 (x 41) (x 109) +
  block8 (x 42) (x 108) +
  block8 (x 44) (x 118) +
  block9 (x 45) (x 117) +
  block9 (x 46) (x 116) +
  block8 (x 47) (x 115) +
  block10 (x 49) (x 58) (x 63) (x 90) (x 99) (x 104) +
  block9 (x 50) (x 96) +
  block8 (x 51) (x 95) +
  block9 (x 52) (x 98) +
  block8 (x 53) (x 97) +
  block8 (x 54) (x 92) +
  block9 (x 55) (x 91) +
  block8 (x 56) (x 94) +
  block9 (x 57) (x 93) +
  block9 (x 59) (x 103) +
  block8 (x 60) (x 102) +
  block8 (x 61) (x 101) +
  block9 (x 62) (x 100) +
  block11 (x 69) (x 134) +
  block12 (x 70) (x 133) +
  block12 (x 71) (x 132) +
  block11 (x 72) (x 131) +
  block12 (x 75) (x 128) +
  block11 (x 76) (x 127) +
  block11 (x 77) (x 126) +
  block12 (x 78) (x 125) +
  block11 (x 160) (x 189) +
  block12 (x 161) (x 188) +
  block12 (x 162) (x 187) +
  block11 (x 163) (x 186) +
  block12 (x 166) (x 183) +
  block11 (x 167) (x 182) +
  block11 (x 168) (x 181) +
  block12 (x 169) (x 180)

theorem projected_real_nonneg (x : Fin 210 → ℝ) : 0 ≤ projected_real x := by
  unfold projected_real
  refine add_nonneg ?_ (block12_nonneg (x 169) (x 180))
  refine add_nonneg ?_ (block11_nonneg (x 168) (x 181))
  refine add_nonneg ?_ (block11_nonneg (x 167) (x 182))
  refine add_nonneg ?_ (block12_nonneg (x 166) (x 183))
  refine add_nonneg ?_ (block11_nonneg (x 163) (x 186))
  refine add_nonneg ?_ (block12_nonneg (x 162) (x 187))
  refine add_nonneg ?_ (block12_nonneg (x 161) (x 188))
  refine add_nonneg ?_ (block11_nonneg (x 160) (x 189))
  refine add_nonneg ?_ (block12_nonneg (x 78) (x 125))
  refine add_nonneg ?_ (block11_nonneg (x 77) (x 126))
  refine add_nonneg ?_ (block11_nonneg (x 76) (x 127))
  refine add_nonneg ?_ (block12_nonneg (x 75) (x 128))
  refine add_nonneg ?_ (block11_nonneg (x 72) (x 131))
  refine add_nonneg ?_ (block12_nonneg (x 71) (x 132))
  refine add_nonneg ?_ (block12_nonneg (x 70) (x 133))
  refine add_nonneg ?_ (block11_nonneg (x 69) (x 134))
  refine add_nonneg ?_ (block9_nonneg (x 62) (x 100))
  refine add_nonneg ?_ (block8_nonneg (x 61) (x 101))
  refine add_nonneg ?_ (block8_nonneg (x 60) (x 102))
  refine add_nonneg ?_ (block9_nonneg (x 59) (x 103))
  refine add_nonneg ?_ (block9_nonneg (x 57) (x 93))
  refine add_nonneg ?_ (block8_nonneg (x 56) (x 94))
  refine add_nonneg ?_ (block9_nonneg (x 55) (x 91))
  refine add_nonneg ?_ (block8_nonneg (x 54) (x 92))
  refine add_nonneg ?_ (block8_nonneg (x 53) (x 97))
  refine add_nonneg ?_ (block9_nonneg (x 52) (x 98))
  refine add_nonneg ?_ (block8_nonneg (x 51) (x 95))
  refine add_nonneg ?_ (block9_nonneg (x 50) (x 96))
  refine add_nonneg ?_ (block10_nonneg (x 49) (x 58) (x 63) (x 90) (x 99) (x 104))
  refine add_nonneg ?_ (block8_nonneg (x 47) (x 115))
  refine add_nonneg ?_ (block9_nonneg (x 46) (x 116))
  refine add_nonneg ?_ (block9_nonneg (x 45) (x 117))
  refine add_nonneg ?_ (block8_nonneg (x 44) (x 118))
  refine add_nonneg ?_ (block8_nonneg (x 42) (x 108))
  refine add_nonneg ?_ (block9_nonneg (x 41) (x 109))
  refine add_nonneg ?_ (block8_nonneg (x 40) (x 106))
  refine add_nonneg ?_ (block9_nonneg (x 39) (x 107))
  refine add_nonneg ?_ (block9_nonneg (x 38) (x 112))
  refine add_nonneg ?_ (block8_nonneg (x 37) (x 113))
  refine add_nonneg ?_ (block9_nonneg (x 36) (x 110))
  refine add_nonneg ?_ (block8_nonneg (x 35) (x 111))
  refine add_nonneg ?_ (block7_nonneg (x 34) (x 43) (x 48) (x 105) (x 114) (x 119))
  refine add_nonneg ?_ (block6_nonneg (x 33) (x 67) (x 81) (x 88) (x 122) (x 136))
  refine add_nonneg ?_ (block5_nonneg (x 32) (x 66) (x 80) (x 89) (x 123) (x 137))
  refine add_nonneg ?_ (block6_nonneg (x 31) (x 65) (x 83) (x 86) (x 120) (x 138))
  refine add_nonneg ?_ (block5_nonneg (x 30) (x 64) (x 82) (x 87) (x 121) (x 139))
  refine add_nonneg ?_ (block6_nonneg (x 29) (x 74) (x 79) (x 84) (x 124) (x 129))
  refine add_nonneg ?_ (block5_nonneg (x 28) (x 68) (x 73) (x 85) (x 130) (x 135))
  refine add_nonneg ?_ (block4_nonneg (x 24) (x 25) (x 151) (x 152) (x 197) (x 198))
  refine add_nonneg ?_ (block3_nonneg (x 23) (x 26) (x 150) (x 153) (x 196) (x 199))
  refine add_nonneg ?_ (block4_nonneg (x 17) (x 20) (x 144) (x 147) (x 202) (x 205))
  refine add_nonneg ?_ (block3_nonneg (x 16) (x 21) (x 143) (x 148) (x 201) (x 206))
  refine add_nonneg ?_ (block4_nonneg (x 15) (x 18) (x 142) (x 145) (x 204) (x 207))
  refine add_nonneg ?_ (block3_nonneg (x 14) (x 19) (x 141) (x 146) (x 203) (x 208))
  refine add_nonneg ?_ (block2_nonneg (x 6) (x 11) (x 158) (x 172) (x 177) (x 191))
  refine add_nonneg ?_ (block1_nonneg (x 5) (x 12) (x 157) (x 171) (x 178) (x 192))
  refine add_nonneg ?_ (block2_nonneg (x 4) (x 9) (x 156) (x 174) (x 175) (x 193))
  refine add_nonneg ?_ (block1_nonneg (x 3) (x 10) (x 155) (x 173) (x 176) (x 194))
  refine add_nonneg ?_ (block2_nonneg (x 2) (x 7) (x 165) (x 170) (x 179) (x 184))
  refine add_nonneg ?_ (block1_nonneg (x 1) (x 8) (x 159) (x 164) (x 185) (x 190))
  exact (block0_nonneg (x 0) (x 13) (x 22) (x 27) (x 140) (x 149) (x 154) (x 195) (x 200) (x 209))

def projected_imag (x : Fin 210 → ℝ) : ℝ :=
  block13 (x 0) (x 13) (x 22) (x 27) (x 140) (x 149) (x 154) (x 195) (x 200) (x 209) +
  block2 (x 1) (x 8) (x 159) (x 164) (x 185) (x 190) +
  block1 (x 2) (x 7) (x 165) (x 170) (x 179) (x 184) +
  block2 (x 3) (x 10) (x 155) (x 173) (x 176) (x 194) +
  block1 (x 4) (x 9) (x 156) (x 174) (x 175) (x 193) +
  block2 (x 5) (x 12) (x 157) (x 171) (x 178) (x 192) +
  block1 (x 6) (x 11) (x 158) (x 172) (x 177) (x 191) +
  block4 (x 14) (x 19) (x 141) (x 146) (x 203) (x 208) +
  block3 (x 15) (x 18) (x 142) (x 145) (x 204) (x 207) +
  block4 (x 16) (x 21) (x 143) (x 148) (x 201) (x 206) +
  block3 (x 17) (x 20) (x 144) (x 147) (x 202) (x 205) +
  block4 (x 23) (x 26) (x 150) (x 153) (x 196) (x 199) +
  block3 (x 24) (x 25) (x 151) (x 152) (x 197) (x 198) +
  block6 (x 28) (x 68) (x 73) (x 85) (x 130) (x 135) +
  block5 (x 29) (x 74) (x 79) (x 84) (x 124) (x 129) +
  block6 (x 30) (x 64) (x 82) (x 87) (x 121) (x 139) +
  block5 (x 31) (x 65) (x 83) (x 86) (x 120) (x 138) +
  block6 (x 32) (x 66) (x 80) (x 89) (x 123) (x 137) +
  block5 (x 33) (x 67) (x 81) (x 88) (x 122) (x 136) +
  block10 (x 34) (x 43) (x 48) (x 105) (x 114) (x 119) +
  block9 (x 35) (x 111) +
  block8 (x 36) (x 110) +
  block9 (x 37) (x 113) +
  block8 (x 38) (x 112) +
  block8 (x 39) (x 107) +
  block9 (x 40) (x 106) +
  block8 (x 41) (x 109) +
  block9 (x 42) (x 108) +
  block9 (x 44) (x 118) +
  block8 (x 45) (x 117) +
  block8 (x 46) (x 116) +
  block9 (x 47) (x 115) +
  block7 (x 49) (x 58) (x 63) (x 90) (x 99) (x 104) +
  block8 (x 50) (x 96) +
  block9 (x 51) (x 95) +
  block8 (x 52) (x 98) +
  block9 (x 53) (x 97) +
  block9 (x 54) (x 92) +
  block8 (x 55) (x 91) +
  block9 (x 56) (x 94) +
  block8 (x 57) (x 93) +
  block8 (x 59) (x 103) +
  block9 (x 60) (x 102) +
  block9 (x 61) (x 101) +
  block8 (x 62) (x 100) +
  block12 (x 69) (x 134) +
  block11 (x 70) (x 133) +
  block11 (x 71) (x 132) +
  block12 (x 72) (x 131) +
  block11 (x 75) (x 128) +
  block12 (x 76) (x 127) +
  block12 (x 77) (x 126) +
  block11 (x 78) (x 125) +
  block12 (x 160) (x 189) +
  block11 (x 161) (x 188) +
  block11 (x 162) (x 187) +
  block12 (x 163) (x 186) +
  block11 (x 166) (x 183) +
  block12 (x 167) (x 182) +
  block12 (x 168) (x 181) +
  block11 (x 169) (x 180)

theorem projected_imag_nonneg (x : Fin 210 → ℝ) : 0 ≤ projected_imag x := by
  unfold projected_imag
  refine add_nonneg ?_ (block11_nonneg (x 169) (x 180))
  refine add_nonneg ?_ (block12_nonneg (x 168) (x 181))
  refine add_nonneg ?_ (block12_nonneg (x 167) (x 182))
  refine add_nonneg ?_ (block11_nonneg (x 166) (x 183))
  refine add_nonneg ?_ (block12_nonneg (x 163) (x 186))
  refine add_nonneg ?_ (block11_nonneg (x 162) (x 187))
  refine add_nonneg ?_ (block11_nonneg (x 161) (x 188))
  refine add_nonneg ?_ (block12_nonneg (x 160) (x 189))
  refine add_nonneg ?_ (block11_nonneg (x 78) (x 125))
  refine add_nonneg ?_ (block12_nonneg (x 77) (x 126))
  refine add_nonneg ?_ (block12_nonneg (x 76) (x 127))
  refine add_nonneg ?_ (block11_nonneg (x 75) (x 128))
  refine add_nonneg ?_ (block12_nonneg (x 72) (x 131))
  refine add_nonneg ?_ (block11_nonneg (x 71) (x 132))
  refine add_nonneg ?_ (block11_nonneg (x 70) (x 133))
  refine add_nonneg ?_ (block12_nonneg (x 69) (x 134))
  refine add_nonneg ?_ (block8_nonneg (x 62) (x 100))
  refine add_nonneg ?_ (block9_nonneg (x 61) (x 101))
  refine add_nonneg ?_ (block9_nonneg (x 60) (x 102))
  refine add_nonneg ?_ (block8_nonneg (x 59) (x 103))
  refine add_nonneg ?_ (block8_nonneg (x 57) (x 93))
  refine add_nonneg ?_ (block9_nonneg (x 56) (x 94))
  refine add_nonneg ?_ (block8_nonneg (x 55) (x 91))
  refine add_nonneg ?_ (block9_nonneg (x 54) (x 92))
  refine add_nonneg ?_ (block9_nonneg (x 53) (x 97))
  refine add_nonneg ?_ (block8_nonneg (x 52) (x 98))
  refine add_nonneg ?_ (block9_nonneg (x 51) (x 95))
  refine add_nonneg ?_ (block8_nonneg (x 50) (x 96))
  refine add_nonneg ?_ (block7_nonneg (x 49) (x 58) (x 63) (x 90) (x 99) (x 104))
  refine add_nonneg ?_ (block9_nonneg (x 47) (x 115))
  refine add_nonneg ?_ (block8_nonneg (x 46) (x 116))
  refine add_nonneg ?_ (block8_nonneg (x 45) (x 117))
  refine add_nonneg ?_ (block9_nonneg (x 44) (x 118))
  refine add_nonneg ?_ (block9_nonneg (x 42) (x 108))
  refine add_nonneg ?_ (block8_nonneg (x 41) (x 109))
  refine add_nonneg ?_ (block9_nonneg (x 40) (x 106))
  refine add_nonneg ?_ (block8_nonneg (x 39) (x 107))
  refine add_nonneg ?_ (block8_nonneg (x 38) (x 112))
  refine add_nonneg ?_ (block9_nonneg (x 37) (x 113))
  refine add_nonneg ?_ (block8_nonneg (x 36) (x 110))
  refine add_nonneg ?_ (block9_nonneg (x 35) (x 111))
  refine add_nonneg ?_ (block10_nonneg (x 34) (x 43) (x 48) (x 105) (x 114) (x 119))
  refine add_nonneg ?_ (block5_nonneg (x 33) (x 67) (x 81) (x 88) (x 122) (x 136))
  refine add_nonneg ?_ (block6_nonneg (x 32) (x 66) (x 80) (x 89) (x 123) (x 137))
  refine add_nonneg ?_ (block5_nonneg (x 31) (x 65) (x 83) (x 86) (x 120) (x 138))
  refine add_nonneg ?_ (block6_nonneg (x 30) (x 64) (x 82) (x 87) (x 121) (x 139))
  refine add_nonneg ?_ (block5_nonneg (x 29) (x 74) (x 79) (x 84) (x 124) (x 129))
  refine add_nonneg ?_ (block6_nonneg (x 28) (x 68) (x 73) (x 85) (x 130) (x 135))
  refine add_nonneg ?_ (block3_nonneg (x 24) (x 25) (x 151) (x 152) (x 197) (x 198))
  refine add_nonneg ?_ (block4_nonneg (x 23) (x 26) (x 150) (x 153) (x 196) (x 199))
  refine add_nonneg ?_ (block3_nonneg (x 17) (x 20) (x 144) (x 147) (x 202) (x 205))
  refine add_nonneg ?_ (block4_nonneg (x 16) (x 21) (x 143) (x 148) (x 201) (x 206))
  refine add_nonneg ?_ (block3_nonneg (x 15) (x 18) (x 142) (x 145) (x 204) (x 207))
  refine add_nonneg ?_ (block4_nonneg (x 14) (x 19) (x 141) (x 146) (x 203) (x 208))
  refine add_nonneg ?_ (block1_nonneg (x 6) (x 11) (x 158) (x 172) (x 177) (x 191))
  refine add_nonneg ?_ (block2_nonneg (x 5) (x 12) (x 157) (x 171) (x 178) (x 192))
  refine add_nonneg ?_ (block1_nonneg (x 4) (x 9) (x 156) (x 174) (x 175) (x 193))
  refine add_nonneg ?_ (block2_nonneg (x 3) (x 10) (x 155) (x 173) (x 176) (x 194))
  refine add_nonneg ?_ (block1_nonneg (x 2) (x 7) (x 165) (x 170) (x 179) (x 184))
  refine add_nonneg ?_ (block2_nonneg (x 1) (x 8) (x 159) (x 164) (x 185) (x 190))
  exact (block13_nonneg (x 0) (x 13) (x 22) (x 27) (x 140) (x 149) (x 154) (x 195) (x 200) (x 209))

theorem projected_nonneg (u : Fin 210 → ℂ) :
    0 ≤ projected_real (fun i => (u i).re) + projected_imag (fun i => (u i).im) :=
  add_nonneg (projected_real_nonneg _) (projected_imag_nonneg _)

end Connect
#check Connect.projected_real_nonneg
#print axioms Connect.projected_real_nonneg
#check Connect.projected_imag_nonneg
#print axioms Connect.projected_imag_nonneg
#check Connect.projected_nonneg
#print axioms Connect.projected_nonneg
