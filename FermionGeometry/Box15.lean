import FermionGeometry.Slice15
noncomputable section
namespace High15
set_option maxHeartbeats 6200000

theorem box_bound {a b c d e K L : ℝ} (mass : a+b+c+d+e=1)
    (ac : a ≤ 0.33469) (bc : b ≤ 0.16944) (cc : c ≤ 0.27149)
    (dc : d ≤ 0.12634) (ec : e ≤ 0.09824)
    (kn : 0 ≤ K) (kc : K ≤ c) (lo : 0.5 ≤ L) (hi : L ≤ 1) :
    58+27*bound a b c d e K L ≤ 90.99914 := by
  have bn : 0.169 ≤ b := by linarith
  have en : 0.098 ≤ e := by linarith
  have dn : 0 ≤ d := by linarith
  have cn := kn.trans kc
  have ln : 0 ≤ L := by linarith
  have pc : 1.62 ≤ cap L := by
    unfold cap
    linarith only [hi,mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]
  have it : (I b c d e)^2 ≤ (I 0.16944 0.27149 0.12634 0.09824)^2 := by
    unfold I
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  have tp : top a b d e K ≤ top 0.33469 0.16944 0.12634 0.09824 0.27149 := by
    unfold top
    apply add_le_add
    · apply add_le_add
      · exact mul_le_mul (max_le_max (by linarith) le_rfl) ec (by linarith)
          ((by norm_num : (0:ℝ) ≤ 1.65547*2.0688).trans (le_max_right _ _))
      · exact mul_le_mul (max_le_max (by linarith) le_rfl) bc (by linarith)
          ((by norm_num : (0:ℝ) ≤ 1.65547).trans (le_max_right _ _))
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ kn (kc.trans cc) _) (by norm_num)
  have bt : be b e L ≤ be 0.16944 0.09824 L := by
    unfold be
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply pow_le_pow_left₀
    · linarith only [en,lo,mul_le_mul_of_nonneg_left bn ln]
    · linarith only [ec,mul_le_mul_of_nonneg_left bc ln]
  have ft : fc c d e L ≤ fc 0.27149 0.12634 0.09824 L := by
    have t : 0.65461*4*d*cap L+max 0 (1.93716*e-0.65461*4*d*0.57522) ≤
        0.65461*4*0.12634*cap L+max 0 (1.93716*0.09824-0.65461*4*0.12634*0.57522) := by
      have dm := mul_le_mul_of_nonneg_right dc (show 0 ≤ cap L-0.57522 by linarith)
      norm_num [max_def]
      split <;> linarith
    have pos : 0 ≤ cap L := by linarith
    have z := mul_le_mul cc t (by positivity) (by norm_num)
    unfold fc
    linarith only [z]
  have bn' : bound a b c d e K L ≤
      bound 0.33469 0.16944 0.27149 0.12634 0.09824 0.27149 L := by
    unfold bound
    linarith only [it,tp,bt,ft]
  have corner : 58+27*bound 0.33469 0.16944 0.27149 0.12634 0.09824 0.27149 L ≤
      90.99914 := by
    unfold bound I top be fc cap
    norm_num [max_def]
    linarith only [hi,sq_nonneg (L-1),mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]
  linarith only [bn',corner]

theorem box {a b c d e K L m r z y η p₂ : ℝ}
    (data : Data a b c d e K L m r z y η)
    (score : 972*p₂ = 58+27*(m^2+(r+z)^2+y^2)) (mass : a+b+c+d+e=1)
    (ac : a ≤ 0.33469) (bc : b ≤ 0.16944) (cc : c ≤ 0.27149)
    (dc : d ≤ 0.12634) (ec : e ≤ 0.09824) (kn : 0 ≤ K) (kc : K ≤ c) :
    972*p₂ ≤ 90.99914 := by
  linarith only [master data,score,box_bound mass ac bc cc dc ec kn kc data.lo data.hi]

end High15
