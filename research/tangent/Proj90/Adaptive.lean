import Proj91.Weights
import Proj91.Tangents

/-! The cost of the BF projection and the price of the CF term vary with
the same smallest squared singular value z. Keep h ≤ (1−z)b instead of
discarding z. All block masses come from the same unnormalised field. -/
noncomputable section
namespace Proj90
open Fock16 Holes16 Fields16 DeletionFock16 Purity16 BFProj Proj91
open scoped InnerProductSpace
set_option maxHeartbeats 5500000

def pays (C S δ : ℝ) : Prop :=
  ∀ (q g z s t i j : ℝ), 0 ≤ z → z ≤ 1/3 → s^2+t^2=1 → i^2 ≤ 1/2 → i^2+j^2 ≤ 3/2 →
    q ≤ (Real.sqrt z+Real.sqrt (4-3*z))/2*s^2+Real.sqrt (1-2*z)*t^2 →
    g^2 ≤ (i*s+j*t)^2 → q + (S-δ*z)*g^2 ≤ C

def fees (b u D τ S δ : ℝ) : Prop :=
  0 < D ∧ 0 < b-u ∧ 0 ≤ u ∧ 0 ≤ δ ∧ 1 < b*D ∧
  τ^2*b ≤ S*(D*b-1) ∧ τ^2*(b+u/3) ≤ (S-δ/3)*(D*(b+u/3)-1)

theorem fee {b u D τ S δ z : ℝ} (f : fees b u D τ S δ)
    (hz : 0 ≤ z) (hu : z ≤ 1/3) :
    0 < b+z*u ∧ 0 < D-(b+z*u)⁻¹ ∧ τ^2/(D-(b+z*u)⁻¹) ≤ S-δ*z := by
  obtain ⟨d0,bu,u0,δ0,d,left,right⟩ := f
  have a : 0 < b+z*u := by linarith only [bu,u0,mul_nonneg hz u0]
  have e : 0 < D-(b+z*u)⁻¹ := by
    rw [sub_pos,← one_div,div_lt_iff₀ a]
    linarith only [d,mul_nonneg d0.le (mul_nonneg hz u0)]
  refine ⟨a,e,(div_le_iff₀ e).mpr ?_⟩
  apply le_of_mul_le_mul_right _ a
  rw [mul_assoc (S-δ*z),sub_mul D,inv_mul_cancel₀ a.ne']
  linarith only [mul_le_mul_of_nonneg_right left (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_right right hz,
    mul_nonneg (mul_nonneg (mul_nonneg δ0 d0.le) u0) (mul_nonneg hz (sub_nonneg.mpr hu))]

theorem adaptive (x : Space) (hx : grade 4 x) (A B C D E τ b w S δ : ℝ)
    (a0 : 0 < A) (d0 : 0 < E) (t0 : 0 ≤ τ)
    (bb : B = b+τ^2/E) (f : fees b w D τ S δ)
    (cond : 1/A+τ^2/(b-w) ≤ E) (cg : pays C S δ) :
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
  obtain ⟨b0,e0,ss⟩ := fee f zl zr
  have cm := cg q g z s t i j zl zr n ic ijc qc gc
  have paid : q + τ^2 / (D-(b+z*w)⁻¹) * g^2 ≤ C :=
    (add_le_add (le_refl q) (mul_le_mul_of_nonneg_right ss (sq_nonneg _))).trans cm
  have saving : (b+z*w)*h + (b-w)*(mass first x 1-h) ≤ b*mass first x 1 := by
    have le : (1+z)*h ≤ mass first x 1 := by
      linarith only [mul_le_mul_of_nonneg_left cap (show 0 ≤ 1+z by positivity),
        mul_nonneg (sq_nonneg z) (FourCut.nonneg x 1)]
    linarith only [mul_le_mul_of_nonneg_left le f.2.2.1]
  have mm := topb.trans (add_le_add (le_refl _) kk)
  have vv : FourCut.Vout x ≤ Y+Z+|VDrop16.z x J| := by
    rw [FourCut.Vout,hvout,Real.sqrt_sq_eq_abs]
    exact (abs_add_le _ _).trans (add_le_add r le_rfl)
  have zp : |VDrop16.z x J|^2 ≤ 4*mass first x 2*mass first x 3*g^2 := by
    rw [sq_abs]; exact fs
  have ap := FourCut.young _ _ _ A (FourCut.nonneg x 0) hU a0 pp
  have aq := FourCut.young _ _ _ (b+z*w) hh (FourCut.nonneg x 3) b0
    (show Q^2 ≤ 4*h*mass first x 3 by linarith only [qq])
  have ax := FourCut.young _ _ _ (b-w) (sub_nonneg.mpr hb) (mul_nonneg (sq_nonneg τ) hU) f.2.1
    (show (τ*Y)^2 ≤ 4*(mass first x 1-h)*(τ^2*U) by linarith only [mul_le_mul_of_nonneg_left yy (sq_nonneg τ)])
  have ay := FourCut.young _ _ _ E hR (mul_nonneg (sq_nonneg τ) (FourCut.nonneg x 1)) d0
    (show (τ*Z)^2 ≤ 4*R*(τ^2*mass first x 1) by linarith only [mul_le_mul_of_nonneg_left zz (sq_nonneg τ)])
  have az := FourCut.young _ _ _ (D-(b+z*w)⁻¹) (FourCut.nonneg x 3)
    (mul_nonneg (mul_nonneg (sq_nonneg τ) (FourCut.nonneg x 2)) (sq_nonneg g)) e0
    (show (τ*|VDrop16.z x J|)^2 ≤ 4*mass first x 3*(τ^2*mass first x 2*g^2) by
      linarith only [mul_le_mul_of_nonneg_left zp (sq_nonneg τ)])
  rw [div_eq_mul_inv] at bb paid
  rw [one_div, div_eq_mul_inv] at cond
  simp only [one_div] at ap aq ax ay az
  unfold Proj91.budget FourCut.M
  linarith only [ap,aq,ax,ay,az,mm,mul_le_mul_of_nonneg_left vv t0,
    mul_le_mul_of_nonneg_right cond hU,mul_le_mul_of_nonneg_right paid (FourCut.nonneg x 2),
    congrArg (fun t : ℝ => E*t) re, congrArg (fun t : ℝ => t*mass first x 1) bb,saving]

theorem tilt (x : Space) (hx : grade 4 x) (unit : ‖x‖^2 = 1)
    (A B C D E τ b w S δ r l h : ℝ)
    (a0 : 0 < A) (d0 : 0 < E) (t0 : 0 ≤ τ)
    (bb : B = b+τ^2/E) (f : fees b w D τ S δ)
    (cond : 1/A+τ^2/(b-w) ≤ E) (rp : 0 < r) (rl : r ≤ 1)
    (test : fit A B C D E r l h) (cg : pays C S δ) :
    FourCut.M x + τ*r*FourCut.Vout x ≤ E - l*FourCut.occupation x -
      h*(2*(CPair.occ x 0 + CPair.occ x 1)-FourCut.occupation x) := by
  have u := (adaptive _ (twist_grade x hx r) _ _ _ _ _ _ _ _ _ _
    a0 d0 t0 bb f cond cg).trans (cost x unit _ _ _ _ _ _ _ _ rp test)
  obtain ⟨m,v⟩ := twist_proj x r rp rl
  rw [m] at u
  linarith only [u,mul_le_mul_of_nonneg_left v t0]

end Proj90
#print axioms Proj90.fee
#print axioms Proj90.adaptive
#print axioms Proj90.tilt
