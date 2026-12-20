import EdgeCheck.Rough
import Edge
noncomputable section
namespace MAAT.Fock.Cap.AB
open MAAT.Cone MAAT.Heavy MAAT.Fock.Tail MAAT.Fock.Cut MAAT.Fock.Rigidity MAAT.Fermion
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

lemma outerDeficit {c e G f l : ℝ} (m : 0.2 ≤ 4*c*e) (g : 0.206 ≤ G) (s : f+l=G)
    (u : f^2 ≤ 4*c*e*G) : ∃ I : ℝ, 0 ≤ I ∧
    (1-5*I)*(4*c*e)*G ≤ f^2 ∧ G+I ≤ 4*c*e+2*l := by
  let I := 4*c*e-f^2/G
  have gp : 0 < G := by linarith only [g]
  have ix : I*G=4*c*e*G-f^2 := by unfold I;rw [sub_mul,div_mul_cancel₀ _ gp.ne']
  have ip : 0 ≤ I := by
    apply nonneg_of_mul_nonneg_left _ gp
    linarith only [u,ix]
  refine ⟨I,ip,?_,?_⟩
  · linarith only [ix,mul_le_mul_of_nonneg_right m (mul_nonneg ip gp.le)]
  · apply le_of_mul_le_mul_right _ gp
    rw [show f=G-l by linarith only [s]] at ix
    linarith only [ix,sq_nonneg l]

lemma wideG {d G l D I : ℝ} (hd : 0 ≤ d) (hi : 0 ≤ I) (hn : 0 ≤ D)
    (gu : G ≤ 0.225) (t : d ≤ 0.002)
    (q : l^2 ≤ (0.516+29*D+255*I)*d^2*G) :
    2*l ≤ 0.682*d+0.04*D+0.34*I := by
  rcases hd.eq_or_lt with h|h
  · rw [← h] at q ⊢
    linarith only [q,hn,hi,sq_nonneg (l-1),show l=0 from sq_eq_zero_iff.mp
      (by linarith only [q,sq_nonneg l])]
  apply le_of_mul_le_mul_right _ h
  have m : 0 ≤ (0.516+29*D+255*I)*d^2 := by positivity
  linarith only [q,mul_le_mul_of_nonneg_left gu m,sq_nonneg (l-0.341*d),
    mul_le_mul_of_nonneg_right t (mul_nonneg hn hd),mul_le_mul_of_nonneg_right t (mul_nonneg hi hd),
    mul_nonneg hn hd,mul_nonneg hi hd,sq_nonneg d]

lemma fluctuation {b c d h δ : ℝ} (p : 0 ≤ δ) (r : δ ≤ 0.03*(b+d)) (hb : 0 ≤ b) (hd : 0 ≤ d) (hh : 0 ≤ h)
    (hl : h ≤ b) (t : b+d ≤ 0.002) :
    (c-1/3)*(-(1000/171)*(b-h)+(14828/4370)*d-b-3*d+δ) ≤
      2*(c-1/3)^2+0.012*(b+d) := by
  let x := -(1000/171)*(b-h)+(14828/4370)*d-b-3*d+δ
  have lo : -6.9*(b+d) ≤ x := by unfold x;linarith
  have up : x ≤ 6.9*(b+d) := by unfold x;linarith
  have p := mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr up)
  change (c-1/3)*x ≤ _
  linarith only [p,mul_le_mul_of_nonneg_left t (add_nonneg hb hd),
    sq_nonneg (4*(c-1/3)-x),hb,hd]

lemma conclude {b c d e M Z G l h R D I δ : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d)
    (lo : 0 ≤ δ) (defect : δ ≤ 0.03*(b+d)) (pos : 0 < b+d) (tiny : b+d ≤ 0.002)
    (eg : e=1/3+δ/4-b/4-c/2-3*d/4)
    (gl : G+I ≤ 4*c*e+2*l) (fl : 2*l ≤ 0.682*d+0.04*D+0.34*I)
    (hr : 0 ≤ R) (hi : 0 ≤ D) (nn : 0 ≤ I) (hh : 0 ≤ h) (hl : h ≤ b)
    (m : M ≤ 25/27+0.556*δ-1.6575*b-2.7625*d+1.95*h+1.90*d-3.315*R-0.5525*D)
    (z : Z ≤ 1.95*(b-h)+3.2*R+1.132*d+0.487*D+
      (c-1/3)*(-(1000/171)*(b-h)+(14828/4370)*d)) :
    M+Z+G < 31/27 := by
  have t := fluctuation (c:=c) lo defect hb hd hh hl tiny
  rw [eg] at gl
  linarith only [m,z,t,gl,fl,defect,hr,hi,nn,pos,hd,hb]

end MAAT.Fock.Cap.AB
