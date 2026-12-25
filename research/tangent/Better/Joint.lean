import Orbit89.Stability

/- The original BFProj.coupled argument gives an existential packet.
   Retain the five actual masses, together with the common projection
   test, throughout the derivation. -/
noncomputable section
namespace Better
open BFProj Fock16 Holes16 Fields16 DeletionFock16 Purity16 FourCut
open scoped InnerProductSpace
set_option maxHeartbeats 5500000

def Actual (a b c d e m v : ℝ) : Prop :=
  ∃ U R h q g P Q X Y Z : ℝ, e = U+R ∧
  0 ≤ U ∧ 0 ≤ R ∧ 0 ≤ h ∧ h ≤ b ∧ Common q g ∧
  P^2 ≤ 4*a*U ∧ Q^2 ≤ 4*d*h ∧ X^2 ≤ 4*(b-h)*U ∧ Y^2 ≤ 4*b*R ∧
  Z^2 ≤ 4*c*d*g^2 ∧ m ≤ P+Q+q*c ∧ v ≤ X+Y+Z

theorem actual_packet (x : Space) (hx : grade 4 x) :
    Actual (mass first x 0) (mass first x 1) (mass first x 2)
      (mass first x 3) (mass first x 4) (M x) (Vout x) := by
  obtain ⟨v,hv,gv,pr⟩ := normal (TopMap16.top x)
  obtain ⟨u,z,hu,hz,zl,zr,bound⟩ := minimum v hv gv
  obtain ⟨J,hJ,hvout,_⟩ := VDrop16.packet x
  obtain ⟨U,R,h,P,Q,Y,Z,re,hU,hR,hh,cap,pp,qq,yy,zz,topb,r⟩ := estimate hx J hJ v hv pr z bound
  have hb : h ≤ mass first x 1 := by linarith only [cap,mul_nonneg zl (FourCut.nonneg x 1)]
  obtain ⟨D,kc⟩ := K_frame x hx v hv gv pr u hu z hz zl zr bound
  obtain ⟨T,ij,tot,zc⟩ := cf_frame x J hJ D
  let C := Blocks16.C x
  have ct : left D C^2+right D C^2+mid D C^2=mass first x 2 := by
    rw [Blocks16.mass_C,CF16.sq_inv Blocks16.B D,CF16.split D (Blocks16.C_skew x),mid_sq]
    rfl
  obtain ⟨q,g,s,t,i,j,n,ic,ijc,qc,gc,kk,fs⟩ := PairAxis.combine
    ((Real.sqrt z+Real.sqrt (4-3*z))/2) (Real.sqrt (1-2*z))
    (left D C) (right D C) (left D T) (right D T) (mid D C) (mid D T)
    _ _ _ _ (by positivity) (Real.sqrt_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (norm_nonneg _) (norm_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (FourCut.nonneg x 3) ij tot ct kc zc
  have cm : Common q g := ⟨z,_,_,s,t,i,j,zl,zr,rfl,rfl,n,ic,ijc,qc,gc⟩
  refine ⟨U,R,h,q,g,P,Q,Y,Z,|VDrop16.z x J|,re,hU,hR,hh,hb,cm,pp,qq,yy,zz,?_,
    topb.trans (add_le_add le_rfl kk),?_⟩
  · rw [sq_abs]
    exact fs
  · rw [FourCut.Vout,hvout,Real.sqrt_sq_eq_abs]
    exact (abs_add_le _ _).trans (add_le_add r le_rfl)

theorem outer_charge {a b c d e U R P L r : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (tot : a+b+c+d+e=1) (deg : 4*a+3*b+2*c+d=L)
    (hi : L ≤ 8/3) (err : b+d+1.5*(a-3*e)^2 ≤ 0.018)
    (re : e = U+R) (hu : 0 ≤ U) (hr : 0 ≤ R) (p : P^2 ≤ 4*a*U)
    (rr : r^2 = 12) :
    r*P + 0.82*(a-3*e)^2 ≤ 2*a + 6*U + R := by
  have j := sq_nonneg (a-3*e+0.11)
  have lower : -0.11 ≤ a-3*e := by linarith only [j,err,hb,hd]
  have ub : 2*a+6*e ≤ 100/41 := by linarith only [tot,deg,hi,j,err,hb,hd]
  have v : (r*P)^2 ≤ 48*a*U := by rw [mul_pow,rr]; linarith only [p]
  have base : r*P ≤ 2*a+6*U := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [v,sq_nonneg (2*a-6*U)]
  have sum : 2*a+6*U+r*P ≤ 200/41 := by linarith only [base,ub,re,hr]
  have gap : r*P+0.82*(a-3*U)^2 ≤ 2*a+6*U := by
    linarith only [v,mul_le_mul_of_nonneg_right sum (sub_nonneg.mpr base)]
  rw [re] at lower ⊢
  linarith only [gap,mul_le_mul_of_nonneg_right lower hr,sq_nonneg R,hr]

theorem actual_curve {a b c d e m v L r t : ℝ}
    (data : Actual a b c d e m v)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (tot : a+b+c+d+e=1) (deg : 4*a+3*b+2*c+d=L)
    (hi : L ≤ 8/3) (err : b+d+1.5*(a-3*e)^2 ≤ 0.018)
    (rp : 0 < r) (rr : r^2 = 12) (tp : 0 ≤ t) (small : t^2/0.94 ≤ 0.028) :
    r*m + t*v + 0.82*(a-3*e)^2 + 0.10*b - 0.078*d ≤
    6-L + (e/2.90 + b/5 + c*(0.52/0.94))*t^2 := by
  obtain ⟨U,R,h,q,g,P,Q,X,Y,Z,re,hu,hr,hh,hb',cm,p,qh,x,y,z,mm,vv⟩ := data
  have pp := outer_charge ha hb hd tot deg hi err re hu hr p rr
  have sp := sq_nonneg t
  have qq : r*Q ≤ 2.90*h+4.138*d := by
    apply Dual89.block hh hd (by norm_num) (by norm_num)
    rw [mul_pow,rr]
    linarith only [qh,mul_nonneg hh hd]
  have xx : t*X ≤ 2.90*(b-h)+(t^2/2.90)*U := by
    apply Dual89.block (sub_nonneg.mpr hb') hu (by norm_num) (by positivity)
    rw [mul_div_cancel₀ _ (by norm_num : (2.90:ℝ) ≠ 0)]
    linarith only [mul_le_mul_of_nonneg_left x sp]
  have yy : t*Y ≤ 5*R+(t^2/5)*b := by
    apply Dual89.block hr hb (by norm_num) (by positivity)
    linarith only [mul_le_mul_of_nonneg_left y sp]
  have zz : t*Z ≤ 0.94*d+(t^2/0.94*g^2)*c := by
    apply Dual89.block hd hc (by norm_num) (by positivity)
    rw [← mul_assoc (0.94:ℝ),mul_div_cancel₀ _ (by norm_num : (0.94:ℝ) ≠ 0)]
    linarith only [mul_le_mul_of_nonneg_left z sp]
  have cg := mul_le_mul_of_nonneg_right (Dual89.joint rp rr cm (by positivity) small) hc
  have extra := mul_nonneg (div_nonneg hr (by norm_num : (0:ℝ) ≤ 2.90)) sp
  rw [re] at tot pp ⊢
  simp only [div_eq_mul_inv] at xx yy zz cg extra ⊢
  linarith only [pp,qq,xx,yy,zz,cg,mul_le_mul_of_nonneg_left mm rp.le,
    mul_le_mul_of_nonneg_left vv tp,tot,deg,extra]

theorem joint_curve82 (x : Space) (hx : grade 4 x) (unit : ‖x‖^2 = 1)
    (v : FourCut.Vout x ≤ 0.08) (err : Orbit89.massError x ≤ 0.018)
    (hi : FourCut.occupation x ≤ 8/3) :
    let a := mass first x 0
    let b := mass first x 1
    let c := mass first x 2
    let d := mass first x 3
    let e := mass first x 4
    let u := FourCut.Vout x
    Real.sqrt 12 * FourCut.M x + 2*u^2 + 0.82*(a-3*e)^2 + 0.10*b - 0.078*d ≤
      6-FourCut.occupation x + (e/2.90 + b/5 + c*(0.52/0.94))*(2*u)^2 := by
  have u : 0 ≤ FourCut.Vout x := Real.sqrt_nonneg _
  have g := actual_curve (actual_packet x hx)
    (FourCut.nonneg x 0) (FourCut.nonneg x 1) (FourCut.nonneg x 2) (FourCut.nonneg x 3)
    ((total_mass first x).trans unit) (FourCut.four x hx unit).2.2.1.symm hi err
    (Real.sqrt_pos.mpr (by norm_num)) (Real.sq_sqrt (by norm_num))
    (show 0 ≤ 2*FourCut.Vout x by positivity)
    (by rw [div_le_iff₀ (by norm_num)]; linarith only [pow_le_pow_left₀ u v 2])
  dsimp only
  linarith only [g]

theorem joint_curve2 (x : Space) (hx : grade 4 x) (unit : ‖x‖^2 = 1)
    (v : FourCut.Vout x ≤ 0.08) (mass : Orbit89.massError x ≤ 0.018)
    (_lo : 2.653 ≤ FourCut.occupation x) (hi : FourCut.occupation x ≤ 8/3) :
    let a := DeletionFock16.mass first x 0
    let b := DeletionFock16.mass first x 1
    let c := DeletionFock16.mass first x 2
    let d := DeletionFock16.mass first x 3
    let e := DeletionFock16.mass first x 4
    let u := FourCut.Vout x
    Real.sqrt 12 * FourCut.M x + 2*u^2 + 0.7*(a-3*e)^2 + 0.10*b - 0.078*d ≤
      6-FourCut.occupation x + (e/2.90 + b/5 + c*(0.52/0.94))*(2*u)^2 := by
  have g := joint_curve82 x hx unit v mass hi
  dsimp only at g ⊢
  linarith only [g,sq_nonneg (DeletionFock16.mass first x 0-3*DeletionFock16.mass first x 4)]

end Better
#check Better.actual_packet
#print axioms Better.actual_packet
#check Better.outer_charge
#print axioms Better.outer_charge
#check Better.actual_curve
#print axioms Better.actual_curve
#check Better.joint_curve82
#print axioms Better.joint_curve82
#check Better.joint_curve2
#print axioms Better.joint_curve2
