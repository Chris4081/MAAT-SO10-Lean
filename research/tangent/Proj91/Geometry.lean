import BFProj.Coupled
import Joint.Supports

/-! A homogeneous five-weight bound. The substitutions below retain the
actual sector masses of the field before eliminating the mixed terms.
The coupled projection is the one used by BFProj.coupled. -/
noncomputable section
namespace Proj91
open Fock16 Holes16 Fields16 DeletionFock16 Purity16 BFProj
open scoped InnerProductSpace
set_option maxHeartbeats 5500000

def budget (x : Space) (A B C D E : ℝ) :=
  A * mass first x 0 + B * mass first x 1 + C * mass first x 2 +
    D * mass first x 3 + E * mass first x 4

theorem support5 (x : Space) (hx : grade 4 x) (A B C D E τ b e σ : ℝ)
    (a0 : 0 < A) (b0 : 0 < b) (e0 : 0 < e) (d0 : 0 < E) (t0 : 0 ≤ τ)
    (bb : B = b+τ^2/E) (ee : D=e+1/b) (ss : σ=τ^2/e)
    (cond : 1/A+τ^2/b ≤ E) (cg : ∀ q g, Common q g → q+σ*g^2 ≤ C) :
    FourCut.M x + τ * FourCut.Vout x ≤ budget x A B C D E := by
  obtain ⟨v,hv,gv,pr⟩ := normal (TopMap16.top x)
  obtain ⟨u,z,hu,hz,zl,zr,bound⟩ := minimum v hv gv
  obtain ⟨J,hJ,hvout,_⟩ := VDrop16.packet x
  obtain ⟨U,R,h,P,Q,Y,Z,re,hU,hR,hh,cap,pp,qq,yy,zz,topb,r⟩ := estimate hx J hJ v hv pr z bound
  have hb : h ≤ mass first x 1 := by linarith only [cap,mul_nonneg zl (FourCut.nonneg x 1)]
  obtain ⟨Fr,kc⟩ := K_frame x hx v hv gv pr u hu z hz zl zr bound
  obtain ⟨T,ij,tot,zc⟩ := cf_frame x J hJ Fr
  let Cs := Blocks16.C x
  have ct : left Fr Cs^2+right Fr Cs^2+mid Fr Cs^2=mass first x 2 := by
    rw [Blocks16.mass_C,CF16.sq_inv Blocks16.B Fr,CF16.split Fr (Blocks16.C_skew x),mid_sq]
    rfl
  obtain ⟨q,g,s,t,i,j,n,ic,ijc,qc,gc,kk,fs⟩ := PairAxis.combine
    ((Real.sqrt z+Real.sqrt (4-3*z))/2) (Real.sqrt (1-2*z))
    (left Fr Cs) (right Fr Cs) (left Fr T) (right Fr T) (mid Fr Cs) (mid Fr T)
    _ _ _ _ (by positivity) (Real.sqrt_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (norm_nonneg _) (norm_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (FourCut.nonneg x 3) ij tot ct kc zc
  have cm : Common q g := ⟨z,_,_,s,t,i,j,zl,zr,rfl,rfl,n,ic,ijc,qc,gc⟩
  have mm := topb.trans (add_le_add (le_refl _) kk)
  have vv : FourCut.Vout x ≤ Y+Z+|VDrop16.z x J| := by
    rw [FourCut.Vout,hvout,Real.sqrt_sq_eq_abs]
    exact (abs_add_le _ _).trans (add_le_add r le_rfl)
  have zp : |VDrop16.z x J|^2 ≤ 4*mass first x 2*mass first x 3*g^2 := by
    rw [sq_abs]; exact fs
  have ap := FourCut.young _ _ _ A (FourCut.nonneg x 0) hU a0 pp
  have aq := FourCut.young _ _ _ b hh (FourCut.nonneg x 3) b0
    (show Q^2 ≤ 4*h*mass first x 3 by linarith only [qq])
  have ax := FourCut.young _ _ _ b (sub_nonneg.mpr hb) (mul_nonneg (sq_nonneg τ) hU) b0
    (show (τ*Y)^2 ≤ 4*(mass first x 1-h)*(τ^2*U) by linarith only [mul_le_mul_of_nonneg_left yy (sq_nonneg τ)])
  have ay := FourCut.young _ _ _ E hR (mul_nonneg (sq_nonneg τ) (FourCut.nonneg x 1)) d0
    (show (τ*Z)^2 ≤ 4*R*(τ^2*mass first x 1) by linarith only [mul_le_mul_of_nonneg_left zz (sq_nonneg τ)])
  have az := FourCut.young _ _ _ e (FourCut.nonneg x 3)
    (mul_nonneg (mul_nonneg (sq_nonneg τ) (FourCut.nonneg x 2)) (sq_nonneg g)) e0
    (show (τ*|VDrop16.z x J|)^2 ≤ 4*mass first x 3*(τ^2*mass first x 2*g^2) by
      linarith only [mul_le_mul_of_nonneg_left zp (sq_nonneg τ)])
  rw [div_eq_mul_inv] at bb ss
  rw [one_div] at ee
  rw [one_div, div_eq_mul_inv] at cond
  simp only [one_div] at ap aq ax ay az
  unfold budget FourCut.M
  linarith only [ap,aq,ax,ay,az,mm,mul_le_mul_of_nonneg_left vv t0,
    mul_le_mul_of_nonneg_right cond hU,mul_le_mul_of_nonneg_right (cg q g cm) (FourCut.nonneg x 2),
    congrArg (fun t : ℝ => E*t) re, congrArg (fun t : ℝ => t*mass first x 1) bb,
    congrArg (fun t : ℝ => t*mass first x 3) ee,congrArg (fun t : ℝ => t*mass first x 2*g^2) ss]
end Proj91
#print axioms Proj91.support5
