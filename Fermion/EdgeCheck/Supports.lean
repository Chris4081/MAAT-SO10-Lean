import EdgeCheck.Tangent
import Edge
noncomputable section
namespace MAAT.Fock.Cap.AB
open MAAT.Cone MAAT.Heavy MAAT.Fock.Tail MAAT.Fock.Cut MAAT.Fock.Rigidity MAAT.Fermion
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

lemma base_Z {b c d U R h q t w Z D : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hu : 0 ≤ U) (hr : 0 ≤ R) (hc : 0 ≤ c) (hz : 0 ≤ Z)
    (hi : 0 ≤ D) (hl : h ≤ b) (tiny : b+d ≤ 0.0001)
    (uc : c ≤ 0.352) (ue : U ≤ 0.176)
    (q0 : q^2 ≤ 4*(U*Z)*(b-h)) (t0 : t^2 ≤ 4*b*R*Z)
    (w0 : w^2 ≤ (2.046*c+733.15*D)*d*Z) (eq : q+t+w=Z) :
    Z ≤ 1.921*(b-h)+0.4*R+1.14*d+0.117*D := by
  have bh := sub_nonneg.mpr hl
  have y := partYoung (x:=q) hz (show 0 ≤ 4*U*(b-h) by positivity)
    (by linarith only [q0]) (367/1000) (by norm_num)
  have f := partYoung (x:=t) hz (show 0 ≤ 4*b*R by positivity)
    (by linarith only [t0]) (1/1000) (by norm_num)
  have g := partYoung (x:=w) hz (show 0 ≤ (2.046*c+733.15*D)*d by positivity)
    (by linarith only [w0]) (632/1000) (by norm_num)
  norm_num [div_div_eq_mul_div] at y f g
  linarith only [y,f,g,eq,hd,bh,hi,mul_le_mul_of_nonneg_right ue bh,
    mul_le_mul_of_nonneg_right uc hd,
    mul_le_mul_of_nonneg_right (show b ≤ 0.0001 by linarith only [hd,tiny]) hr,
    mul_le_mul_of_nonneg_left (show d ≤ 0.0001 by linarith only [hb,tiny]) hi]

lemma fine_Z {b c d U R h q t w Z D : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hu : 0 ≤ U) (hr : 0 ≤ R) (hc : 0 ≤ c) (hz : 0 ≤ Z)
    (hi : 0 ≤ D) (hl : h ≤ b) (tiny : b+d ≤ 0.0001)
    (uc : c ≤ 0.338) (ue : U ≤ 0.169)
    (q0 : q^2 ≤ 4*(U*Z)*(b-h)) (t0 : t^2 ≤ 4*b*R*Z)
    (w0 : w^2 ≤ (2.046*c+733.15*D)*d*Z) (eq : q+t+w=Z) :
    Z ≤ 1.921*(b-h)+0.4*R+1.07*d+0.117*D := by
  have bh := sub_nonneg.mpr hl
  have y := partYoung (x:=q) hz (show 0 ≤ 4*U*(b-h) by positivity)
    (by linarith only [q0]) (352/1000) (by norm_num)
  have f := partYoung (x:=t) hz (show 0 ≤ 4*b*R by positivity)
    (by linarith only [t0]) (1/1000) (by norm_num)
  have g := partYoung (x:=w) hz (show 0 ≤ (2.046*c+733.15*D)*d by positivity)
    (by linarith only [w0]) (647/1000) (by norm_num)
  norm_num [div_div_eq_mul_div] at y f g
  linarith only [y,f,g,eq,hd,bh,hi,mul_le_mul_of_nonneg_right ue bh,
    mul_le_mul_of_nonneg_right uc hd,
    mul_le_mul_of_nonneg_right (show b ≤ 0.0001 by linarith only [hd,tiny]) hr,
    mul_le_mul_of_nonneg_left (show d ≤ 0.0001 by linarith only [hb,tiny]) hi]

end MAAT.Fock.Cap.AB
