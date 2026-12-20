import EdgeCheck.Supports
import Edge
noncomputable section
namespace MAAT.Fock.Cap.AB
open MAAT.Cone MAAT.Heavy MAAT.Fock.Tail MAAT.Fock.Cut MAAT.Fock.Rigidity MAAT.Fermion
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

lemma residual {b c d e M Z G f l h R D δ : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d)
    (_lo : 0 ≤ δ) (defect : δ ≤ 0.075*(b+d)) (tiny : b+d ≤ 0.0001)
    (goal : 31/27 ≤ M+Z+G)
    (hc : 0.315 ≤ c) (eg : e=1/3+δ/4-b/4-c/2-3*d/4)
    (hg : 0.221 ≤ G) (_hg' : G ≤ 0.224) (low : f+l=G) (ce0 : f^2 ≤ 4*c*e*G)
    (l0 : l ≤ 0.474*d) (hr : 0 ≤ R) (hi : 0 ≤ D)
    (m : M ≤ 25/27+0.556*δ-1.665*b-2.775*d+1.921*h+1.929*d-3.33*R-0.555*D)
    (z : Z ≤ 1.921*(b-h)+0.4*R+1.14*d+0.117*D)
    (g : 4*c*e ≤ 2/9-2*(c-1/3)^2+0.352*δ-0.315*(b+3*d)) :
    0.329 ≤ c ∧ c ≤ 0.338 ∧ e ≤ 0.169 ∧ 2*D ≤ 0.000784*c ∧
    3.9992*c*e*G ≤ f^2 ∧ G ≤ 4*c*e+2*l := by
  let I := 4*c*e-f^2/G
  have gp : 0 < G := by linarith only [hg]
  have ix : I*G=4*c*e*G-f^2 := by unfold I;rw [sub_mul,div_mul_cancel₀ _ gp.ne']
  have ip : 0 ≤ I := by
    apply nonneg_of_mul_nonneg_left _ gp
    linarith only [ce0,ix]
  have gl : G+I ≤ 4*c*e+2*l := by
    apply le_of_mul_le_mul_right _ gp
    rw [show f=G-l by linarith only [low]] at ix
    linarith only [ix,sq_nonneg l]
  have key : 0.438*D+I+2*(c-1/3)^2 ≤ 0.366*(b+d) := by
    linarith only [m,z,goal,gl,g,l0,hb,hd,hr,defect]
  have cl : 0.329 ≤ c := by linarith only [key,ip,hi,tiny,sq_nonneg (c-0.329)]
  have cu : c ≤ 0.338 := by linarith only [key,ip,hi,tiny,sq_nonneg (c-0.338)]
  refine ⟨cl,cu,by linarith only [eg,cl,defect,hb,hd],?_,?_,by linarith only [ip,gl]⟩
  · linarith only [key,ip,tiny,hc,sq_nonneg (c-1/3)]
  · have u : I ≤ 0.0008*c*e := by
      linarith only [key,hi,tiny,sq_nonneg (c-1/3),gl,hg,l0,hb]
    linarith only [ix,mul_le_mul_of_nonneg_right u gp.le]

lemma finishEdge {b c d e M Z G l h R D δ : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d)
    (lo : 0 ≤ δ) (defect : δ ≤ 0.075*(b+d)) (pos : 0 < b+d)
    (cl : 0.329 ≤ c) (cu : c ≤ 0.338) (eg : e=1/3+δ/4-b/4-c/2-3*d/4)
    (hg' : G ≤ 0.224) (gl : G ≤ 4*c*e+2*l) (f : l^2 ≤ 0.528*d^2*G)
    (hr : 0 ≤ R) (hi : 0 ≤ D)
    (m : M ≤ 25/27+0.556*δ-1.665*b-2.775*d+1.921*h+1.929*d-3.33*R-0.555*D)
    (z : Z ≤ 1.921*(b-h)+0.4*R+1.07*d+0.117*D) :
    M+Z+G < 31/27 := by
  have l0 : l ≤ 0.344*d := by
    by_contra! h
    linarith only [f,mul_pos (sub_pos.mpr h) (show 0<l+0.344*d by linarith only [h,hd]),
      mul_le_mul_of_nonneg_left hg' (sq_nonneg d),sq_nonneg d]
  have u : 4*c*e ≤ 2/9+0.338*δ-0.329*(b+3*d) := by
    rw [eg]
    linarith only [sq_nonneg (c-1/3),mul_le_mul_of_nonneg_right cu lo,
      mul_le_mul_of_nonneg_right cl (show 0≤b+3*d by linarith only [hb,hd])]
  linarith only [m,z,l0,gl,u,hr,hi,defect,pos,hb,hd]

end MAAT.Fock.Cap.AB
