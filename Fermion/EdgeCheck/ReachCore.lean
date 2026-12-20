import EdgeCheck.Core
import Edge
noncomputable section
namespace MAAT.Fock.Cap.AB
open MAAT.Cone MAAT.Heavy MAAT.Fock.Tail MAAT.Fock.Cut MAAT.Fock.Rigidity MAAT.Fermion
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

lemma yzReach {a b c d e U R h x y z r δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hu : 0 ≤ U) (hr : 0 ≤ R) (H : 0 ≤ h)
    (tot : a+b+c+d+e=1) (occ : 4*a+3*b+2*c+d=8/3-δ) (E : U+R=e)
    (lo : 0 ≤ δ) (rd : 3.30 ≤ r) (ru : r ≤ 10/3)
    (s : x+y+z=r) (xx : x^2 ≤ 48*a*U) (yy : y^2 ≤ 48*d*h) (zz : z^2 ≤ 16*c^2) :
    r^2/12 ≤ 25/27+0.556*δ-1.6575*b-2.7625*d+1.961*h+1.889*d-3.315*R-0.5525*(4*c-z) := by
  have x0 : x ≤ 2*a+6*U := by
    by_contra! h
    linarith only [xx,mul_pos (sub_pos.mpr h) (show 0<x+(2*a+6*U) by linarith only [ha,hu,h]),
      sq_nonneg (2*a-6*U)]
  have z0 : z ≤ 4*c := by
    by_contra! h
    linarith only [zz,mul_pos (sub_pos.mpr h) (show 0<z+4*c by linarith only [hc,h])]
  have t : r-10/3 ≤ δ-3*b-5*d+y-6*R-(4*c-z) := by
    linarith only [tot,occ,E,s,x0]
  have u := mul_le_mul_of_nonneg_right t (show 0 ≤ r+10/3 by linarith only [rd])
  have y0 : y*(r+10/3)/12 ≤ 1.961*h+1.889*d := by
    have k : 5/9*|y| ≤ 1.961*h+1.889*d := by
      by_contra! q
      have g := mul_pos (sub_pos.mpr q)
        (show 0<5/9*|y|+(1.961*h+1.889*d) by linarith only [q,hd,H])
      have a := sq_abs y
      linarith only [a,g,yy,sq_nonneg (1.961*h-1.889*d),mul_nonneg hd H]
    linarith only [k,mul_le_mul_of_nonneg_right (le_abs_self y)
      (show 0 ≤ r+10/3 by linarith only [rd]),mul_le_mul_of_nonneg_right ru (abs_nonneg y)]
  have v : 0 ≤ 3*b+5*d+6*R+(4*c-z) := by linarith only [hb,hd,hr,z0]
  linarith only [u,y0,mul_le_mul_of_nonneg_right rd v,
    mul_le_mul_of_nonneg_right ru lo,lo,hb,hd,hr,z0]

lemma trimReach {a b c d e U R h x y z M δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hu : 0 ≤ U) (hr : 0 ≤ R) (hh : 0 ≤ h)
    (tot : a+b+c+d+e=1) (occ : 4*a+3*b+2*c+d=8/3-δ) (E : U+R=e)
    (lo : 0 ≤ δ) (rd : 3.30^2 ≤ 12*M) (ru : M ≤ 25/27)
    (s : x+y+z=M) (xx : 4*a*M*U=x^2) (yy : y^2 ≤ 4*(d*M)*h) (zz : 3*z^2 ≤ 4*c^2*M) :
    ∃ D : ℝ, 0 ≤ D ∧ M*c*(4*c-2*D) ≤ 3*z^2 ∧
      M ≤ 25/27+0.556*δ-1.6575*b-2.7625*d+1.961*h+1.889*d-3.315*R-0.5525*D := by
  let r := Real.sqrt (12*M)
  have pm : 0 < M := by linarith only [rd]
  have r2 : r^2=12*M := Real.sq_sqrt (by positivity)
  have rp : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have rl : 3.30 ≤ r := by
    by_contra! h
    linarith only [mul_pos (sub_pos.mpr h) (show 0<3.30+r by linarith only [rp]),rd,r2]
  have rh : r ≤ 10/3 := by linarith only [ru,r2,sq_nonneg (r-10/3)]
  have sum : 12*x/r+12*y/r+12*z/r=r := by
    rw [← add_div,← add_div,div_eq_iff rp.ne']
    linarith only [r2,s]
  have zr : (12*z/r)^2 ≤ 16*c^2 := by
    rw [div_pow,r2,div_le_iff₀ (by positivity : 0 < 12*M)]
    linarith only [zz]
  have l := yzReach ha hb hc hd hu hr hh tot occ E lo rl rh sum
    (by rw [div_pow,r2,div_le_iff₀ (by positivity : 0 < 12*M)];linarith only [xx])
    (by rw [div_pow,r2,div_le_iff₀ (by positivity : 0 < 12*M)];linarith only [yy]) zr
  refine ⟨4*c-12*z/r,?_,?_,by linarith only [l,r2]⟩
  · linarith only [sq_nonneg (12*z/r-4*c),zr,
      le_of_sq_le_sq (show (12*z/r)^2 ≤ (4*c)^2 by linarith only [zr]) (by positivity : 0 ≤ 4*c)]
  · have u : (12*z/r)^2*M=12*z^2 := by rw [div_pow,r2];field_simp
    linarith only [u,mul_nonneg pm.le (sq_nonneg (4*c-12*z/r))]


lemma reachZ {b c d U R h q t w Z D : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hu : 0 ≤ U) (hr : 0 ≤ R) (hc : 0 ≤ c) (hz : 0 ≤ Z)
    (hi : 0 ≤ D) (hl : h ≤ b) (tiny : b+d ≤ 0.003)
    (ue : U ≤ 1/3-c/2)
    (q0 : q^2 ≤ 4*(U*Z)*(b-h)) (t0 : t^2 ≤ 4*b*R*Z)
    (w0 : w^2 ≤ (2.3182*c+114.21*D)*d*Z) (eq : q+t+w=Z) :
    Z ≤ 1.961*(b-h)+3.25*R+1.178*d+0.5221*D+
      (c-1/3)*(-(100/17)*(b-h)+(23182/6563)*d) := by
  have bh := sub_nonneg.mpr hl
  have y := partYoung (x:=q) hz (show 0 ≤ 4*U*(b-h) by positivity)
    (by linarith only [q0]) (34/100) (by norm_num)
  have f := partYoung (x:=t) hz (show 0 ≤ 4*b*R by positivity)
    (by linarith only [t0]) (37/10000) (by norm_num)
  have g := partYoung (x:=w) hz (show 0 ≤ (2.3182*c+114.21*D)*d by positivity)
    (by linarith only [w0]) (6563/10000) (by norm_num)
  norm_num [div_div_eq_mul_div] at y f g
  linarith only [y,f,g,eq,hr,hd,bh,hi,mul_le_mul_of_nonneg_right ue bh,
    mul_le_mul_of_nonneg_right (show b ≤ 0.003 by linarith only [hd,tiny]) hr,
    mul_le_mul_of_nonneg_left (show d ≤ 0.003 by linarith only [hb,tiny]) hi]

end MAAT.Fock.Cap.AB
