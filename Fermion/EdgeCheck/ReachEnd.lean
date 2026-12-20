import EdgeCheck.Rough
import Edge
noncomputable section
namespace MAAT.Fock.Cap.AB
open MAAT.Cone MAAT.Heavy MAAT.Fock.Tail MAAT.Fock.Cut MAAT.Fock.Rigidity MAAT.Fermion
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

lemma reachG {d G l D I : ℝ} (hd : 0 ≤ d) (hi : 0 ≤ I) (hn : 0 ≤ D)
    (gu : G ≤ 0.225) (t : d ≤ 0.003)
    (q : l^2 ≤ (0.517+15*D+425*I)*d^2*G) :
    2*l ≤ 0.683*d+0.03*D+0.85*I := by
  rcases hd.eq_or_lt with h|h
  · rw [← h] at q ⊢
    linarith only [q,hn,hi,sq_nonneg (l-1),show l=0 from sq_eq_zero_iff.mp
      (by linarith only [q,sq_nonneg l])]
  apply le_of_mul_le_mul_right _ h
  have m : 0 ≤ (0.517+15*D+425*I)*d^2 := by positivity
  linarith only [q,mul_le_mul_of_nonneg_left gu m,sq_nonneg (l-0.3415*d),
    mul_le_mul_of_nonneg_right t (mul_nonneg hn hd),mul_le_mul_of_nonneg_right t (mul_nonneg hi hd),
    mul_nonneg hn hd,mul_nonneg hi hd,sq_nonneg d]

lemma reach_fluctuation {b c d h δ : ℝ} (p : 0 ≤ δ) (r : δ ≤ 0.01*(b+d)) (hb : 0 ≤ b) (hd : 0 ≤ d) (hh : 0 ≤ h)
    (hl : h ≤ b) (t : b+d ≤ 0.003) :
    (c-1/3)*(-(100/17)*(b-h)+(23182/6563)*d-b-3*d+δ) ≤
      2*(c-1/3)^2+0.018*b+0.0002*d := by
  let x := -(100/17)*(b-h)+(23182/6563)*d-b-3*d+δ
  have lo : -6.9*b ≤ x := by unfold x;linarith
  have up : x ≤ 0.6*d := by unfold x;linarith
  have s : x^2 ≤ 6.9^2*b^2+0.6^2*d^2 := by
    rcases le_total x 0 with k|k
    · linarith only [mul_nonneg (sub_nonneg.mpr lo) (show 0≤6.9*b-x by linarith),sq_nonneg d]
    · linarith only [mul_nonneg (sub_nonneg.mpr up) (show 0≤0.6*d+x by linarith),sq_nonneg b]
  change (c-1/3)*x ≤ _
  linarith only [s,mul_le_mul_of_nonneg_right t hb,mul_le_mul_of_nonneg_right t hd,
    mul_nonneg hb hd,sq_nonneg (4*(c-1/3)-x),hb,hd]

lemma reach_conclude {b c d e M Z G l h R D I δ : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d)
    (lo : 0 ≤ δ) (defect : δ ≤ 0.01*(b+d)) (pos : 0 < b+d) (tiny : b+d ≤ 0.003)
    (eg : e=1/3+δ/4-b/4-c/2-3*d/4)
    (gl : G+I ≤ 4*c*e+2*l) (fl : 2*l ≤ 0.683*d+0.03*D+0.85*I)
    (hr : 0 ≤ R) (hi : 0 ≤ D) (nn : 0 ≤ I) (hh : 0 ≤ h) (hl : h ≤ b)
    (m : M ≤ 25/27+0.556*δ-1.6575*b-2.7625*d+1.961*h+1.889*d-3.315*R-0.5525*D)
    (z : Z ≤ 1.961*(b-h)+3.25*R+1.178*d+0.5221*D+
      (c-1/3)*(-(100/17)*(b-h)+(23182/6563)*d)) :
    M+Z+G < 31/27 := by
  have t := reach_fluctuation (c:=c) lo defect hb hd hh hl tiny
  rw [eg] at gl
  linarith only [m,z,t,gl,fl,defect,hr,hi,nn,pos,hd,hb]

end MAAT.Fock.Cap.AB
