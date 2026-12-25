import Attack90.Tail
import Proj91.Tangents

/-! A family of exclusions at the actual target W = 32/27. -/
noncomputable section
namespace Attack90
open Fock16 Holes16 FourCut Purity16 Finset DeletionFock16 BFProj Fields16
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6200000

theorem supportK (x : Space) (hx : grade 4 x) (unit : ‖x‖^2=1)
    (D l : ℝ) (a0 : 0 < D-4*l) (b0 : 0 < D-3*l)
    (a1 : 1/(D-4*l) ≤ D) (b1 : 1/(D-3*l) ≤ D-l)
    (cost : Geom16.K x ≤ (D-2*l)*mass first x 2) :
    M x ≤ D-l*occupation x := by
  obtain ⟨v,hv,gv,pr⟩ := normal (TopMap16.top x)
  obtain ⟨u,z,hu,hz,zl,zr,bound⟩ := minimum v hv gv
  obtain ⟨J,hJ,hvout,_⟩ := VDrop16.packet x
  obtain ⟨U,R,h,P,Q,Y,Z,re,hU,hR,hh,cap,pp,qq,yy,zz,topb,r⟩ := estimate hx J hJ v hv pr z bound
  have hb : h ≤ mass first x 1 := by linarith only [cap,mul_nonneg zl (FourCut.nonneg x 1)]
  have tot := total_mass first x
  rw [unit] at tot
  have deg := (FourCut.four x hx unit).2.2.1
  have p := FourCut.young _ _ _ _ (FourCut.nonneg x 0) hU a0 pp
  have q := FourCut.young _ _ _ _ hh (FourCut.nonneg x 3) b0
    (show Q^2 ≤ 4*h*mass first x 3 by linarith only [qq])
  have d0 : 0 < D := by linarith only [a1,one_div_pos.mpr a0]
  have aa := mul_le_mul_of_nonneg_right a1 hU
  have bb := mul_le_mul_of_nonneg_right b1 (FourCut.nonneg x 3)
  simp only [one_div] at aa bb p q
  unfold M
  linarith only [topb,cost,p,q,aa,bb,mul_le_mul_of_nonneg_left hb b0.le,
    congrArg (D * ·) tot,congrArg (l * ·) deg,congrArg (D * ·) re,mul_nonneg d0.le hR]

def valid (L S V Z p r D l : ℝ) : Prop :=
  S ≤ 1 ∧ 0 < Z ∧ 0 ≤ l ∧ 0 < p ∧ 0 < r ∧ r ≤ 3*p ∧
  2*Z*(6-L)^2/12 + V^2 + 6*S-3*S^2 < 64/27 ∧
  Proj91.top p r Z ≤ D-2*l ∧
  0 < D-4*l ∧ 0 < D-3*l ∧ 1/(D-4*l) ≤ D ∧ 1/(D-3*l) ≤ D-l ∧
  (D-l*L)^2 + V^2/2 + (4-L)^2/8 < 32/27

theorem box (x : Space) (hx : grade 4 x) (unit : ‖x‖^2=1)
    (L S V Z p r D l : ℝ) (test : valid L S V Z p r D l)
    (lo : L ≤ occupation x) (bot : tail x ≤ S) (mid : Vout x ≤ V) :
    CPair.wt (CPair.coeff x) < 32/27 := by
  obtain ⟨s1,z0,l0,p0,r0,ord,sep,k,a,b,c,d,e⟩ := test
  obtain ⟨hl,_,_,w,q,_,mz⟩ := four x hx unit
  have h4 := pow_le_pow_left₀ (sub_nonneg.mpr hl) (sub_le_sub_left lo 4) 2
  have h6 := pow_le_pow_left₀ (show 0 ≤ 6-occupation x by linarith only [hl])
    (sub_le_sub_left lo 6) 2
  have v := pow_le_pow_left₀ (show 0 ≤ Vout x from Real.sqrt_nonneg _) mid 2
  obtain ⟨z,zl,zr,cost,hz,_⟩ := coupled_tail x hx unit
  by_contra! h
  have zz : Z ≤ z := by
    by_contra! less
    have mm : 12*M x^2 ≤ (6-L)^2 := mz.trans h6
    linarith only [sep,h,v,hz,mul_le_mul_of_nonneg_left mm z0.le,
      mul_le_mul_of_nonneg_right less.le (sq_nonneg (M x)),
      pow_le_pow_left₀ (sub_nonneg.mpr s1) (sub_le_sub_left bot 1) 2]
  have t : Proj91.top p r z ≤ D-2*l := by
    refine le_trans ?_ k
    unfold Proj91.top Proj91.tangent
    field_simp
    linarith only [mul_nonneg (sub_nonneg.mpr ord) (sub_nonneg.mpr zz)]
  have bound : (Real.sqrt z+Real.sqrt (4-3*z))/2 ≤ D-2*l := by
    unfold Proj91.top at t
    linarith only [t,Proj91.tangent_bound p _ p0 zl,
      Proj91.tangent_bound r (4-3*z) r0 (by linarith only [zr])]
  have kk := cost.trans (mul_le_mul_of_nonneg_right bound (FourCut.nonneg x 2))
  have u := supportK x hx unit D l a b c d kk
  have up : M x ≤ D-l*L := u.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left lo l0) _)
  linarith only [h,w,q,h4,v,e,pow_le_pow_left₀ (show 0 ≤ M x from norm_nonneg _) up 2]

end Attack90
#print axioms Attack90.supportK
#print axioms Attack90.box
