import EdgeCheck.Residual
import Edge
noncomputable section
namespace MAAT.Fock.Cap.AB
open MAAT.Cone MAAT.Heavy MAAT.Fock.Tail MAAT.Fock.Cut MAAT.Fock.Rigidity MAAT.Fermion
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

lemma trim {a b c d e U R h x y z M δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hu : 0 ≤ U) (hr : 0 ≤ R) (hh : 0 ≤ h)
    (tot : a+b+c+d+e=1) (occ : 4*a+3*b+2*c+d=8/3-δ) (E : U+R=e)
    (lo : 0 ≤ δ) (rd : 3.33^2 ≤ 12*M) (ru : M ≤ 25/27)
    (s : x+y+z=M) (xx : 4*a*M*U=x^2) (yy : y^2 ≤ 4*(d*M)*h) (zz : 3*z^2 ≤ 4*c^2*M) :
    ∃ D : ℝ, 0 ≤ D ∧ M*c*(4*c-2*D) ≤ 3*z^2 ∧
      M ≤ 25/27+0.556*δ-1.665*b-2.775*d+1.921*h+1.929*d-3.33*R-0.555*D := by
  let r := Real.sqrt (12*M)
  have pm : 0 < M := by linarith only [rd]
  have r2 : r^2=12*M := Real.sq_sqrt (by positivity)
  have rp : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have rl : 3.33 ≤ r := by
    by_contra! h
    linarith only [mul_pos (sub_pos.mpr h) (show 0<3.33+r by linarith only [rp]),rd,r2]
  have rh : r ≤ 10/3 := by linarith only [ru,r2,sq_nonneg (r-10/3)]
  have sum : 12*x/r+12*y/r+12*z/r=r := by
    rw [← add_div,← add_div,div_eq_iff rp.ne']
    linarith only [r2,s]
  have zr : (12*z/r)^2 ≤ 16*c^2 := by
    rw [div_pow,r2,div_le_iff₀ (by positivity : 0 < 12*M)]
    linarith only [zz]
  have l := yzEdge ha hb hc hd hu hr hh tot occ E lo rl rh sum
    (by rw [div_pow,r2,div_le_iff₀ (by positivity : 0 < 12*M)];linarith only [xx])
    (by rw [div_pow,r2,div_le_iff₀ (by positivity : 0 < 12*M)];linarith only [yy]) zr
  refine ⟨4*c-12*z/r,?_,?_,by linarith only [l,r2]⟩
  · linarith only [sq_nonneg (12*z/r-4*c),zr,
      le_of_sq_le_sq (show (12*z/r)^2 ≤ (4*c)^2 by linarith only [zr]) (by positivity : 0 ≤ 4*c)]
  · have u : (12*z/r)^2*M=12*z^2 := by rw [div_pow,r2];field_simp
    linarith only [u,mul_nonneg pm.le (sq_nonneg (4*c-12*z/r))]

lemma startZ (X : Four) : Z X ≤ 8*N (B X)*N (E X)+12*N (C X)*N (F X) := by
  have a := en_pos (mix (E X) (B X)- (1:ℝ) • mix (F X) (C X))
  rw [expand_en] at a
  have b : en (mix (E X) (B X)) ≤ 4*N (E X)*N (B X) := by_head X (B X)
  have c : en (mix (F X) (C X)) ≤ 6*N (C X)*N (F X) := cf X
  rw [Z,band_eq,show ∀ x y : Space, en (x+y)=en x + 2*br x y+en y by
    intro x y
    simpa using expand_en x y (-1)]
  linarith only [a,b,c]

theorem f_square (X : Four) : wedgeSq (F X) ≤ N (F X)^2 := by
  have b : F (F X)=F X := by
    funext s
    by_cases hs : deg s.val=1 <;> simp [F,Cut.block,hs]
  have eq : low (F X)=oct0 (F X) := by
    funext s
    unfold low
    split
    · rfl
    · rename_i h
      exact (oct_layer X 1 s h).symm
  have e := low_energy (F X)
  rw [eq,oct_norm] at e
  have k := (low_bounds (F X)).2
  change br (oct0 (F (F X))) (low (F X))^2 ≤ _ at k
  rw [eq,b,← en,oct_norm,← e] at k
  rcases (en_pos (oct0 (F X))).eq_or_lt with h|h
  · rw [oct_norm] at h
    rw [← h]
    exact sq_nonneg _
  rw [oct_norm] at h
  apply le_of_mul_le_mul_right _ h
  linarith only [k]

end MAAT.Fock.Cap.AB
