import Better.Result

/- Retain the loss of the secondary singular direction in the common test.
The coefficient 1/2 is excluded in this scalar relaxation, even at u=7/10000. -/
noncomputable section
namespace Connect
open BFProj Fock16 Holes16 Fields16 DeletionFock16 Purity16 FourCut Better
set_option maxHeartbeats 6500000

theorem halfFails :
    ∃ (q g : ℝ), Common q g ∧ 4+0.5*0.0007 < Real.sqrt 12*q + 0.0007*g^2 := by
  let r := Real.sqrt 12
  let s : ℝ := 399999999/400000001
  let t : ℝ := 40000/400000001
  let i : ℝ := 0.7071067
  let g := i*s+t
  have rr : r^2 = 12 := Real.sq_sqrt (by norm_num)
  have rp : 0 ≤ r := Real.sqrt_nonneg _
  have ks : (Real.sqrt (1/3)+Real.sqrt (4-3*(1/3)))/2 = r/3 := by
    have e₁ : Real.sqrt (1/3) = r/6 := by
      apply (pow_left_inj₀ (Real.sqrt_nonneg _) (by positivity) (show (2:ℕ) ≠ 0 by decide)).mp
      rw [Real.sq_sqrt (by norm_num)]
      linarith only [rr]
    have e₂ : Real.sqrt (4-3*(1/3)) = r/2 := by
      apply (pow_left_inj₀ (Real.sqrt_nonneg _) (by positivity) (show (2:ℕ) ≠ 0 by decide)).mp
      rw [Real.sq_sqrt (by norm_num)]
      linarith only [rr]
    rw [e₁,e₂]
    ring
  refine ⟨r/3*s^2,g,?_,?_⟩
  · exact ⟨1/3,r/3,_,s,t,i,1,by norm_num,le_rfl,ks.symm,rfl,by norm_num [s,t],
      by norm_num [i],by norm_num [i],le_add_of_nonneg_right (by positivity),by simp [g]⟩
  · change _ < r*(r/3*s^2) + _
    unfold g i s t
    linarith only [rr]

theorem nearJoint {r q g u : ℝ} (rp : 0 < r) (rr : r^2 = 12)
    (h : Common q g) (lo : 0 ≤ u) (hi : u ≤ 0.0007) :
    r*q + u*g^2 ≤ 4 + 0.501*u := by
  obtain ⟨z,k,β,s,t,i,j,hz,hu,rfl,rfl,n,ic,ij,p,f⟩ := h
  have k : r*((Real.sqrt z+Real.sqrt (4-3*z))/2) ≤ 4 := by
    linarith only [rr,Real.sq_sqrt hz,Real.sq_sqrt (show 0 ≤ 4-3*z by linarith),
      sq_nonneg (Real.sqrt z-r/6),sq_nonneg (Real.sqrt (4-3*z)-r/2)]
  have t1 : Real.sqrt (1-2*z) ≤ 1 := by
    apply le_of_sq_le_sq _ (by norm_num)
    linarith only [Real.sq_sqrt (show 0 ≤ 1-2*z by linarith),hz]
  have b : r*Real.sqrt (1-2*z) ≤ 3.465 := by
    linarith only [mul_le_mul_of_nonneg_left t1 rp.le,rr,sq_nonneg (r-3.465)]
  have qq : r*q ≤ 4-0.535*t^2 := by
    linarith only [mul_le_mul_of_nonneg_left p rp.le,n,
      mul_le_mul_of_nonneg_right k (sq_nonneg s), mul_le_mul_of_nonneg_right b (sq_nonneg t)]
  have gg : g^2 ≤ 0.501+751*t^2 := by
    linarith only [f,sq_nonneg (i*s-500*j*t),mul_le_mul_of_nonneg_right ic (sq_nonneg s),
      mul_le_mul_of_nonneg_right (show j^2 ≤ 3/2 by linarith only [ij,sq_nonneg i]) (sq_nonneg t),
      n,sq_nonneg t]
  linarith only [qq,mul_le_mul_of_nonneg_left gg lo,mul_le_mul_of_nonneg_right hi (sq_nonneg t),
    sq_nonneg t]

theorem nearActual {a b c d e m v L r t : ℝ}
    (data : Actual a b c d e m v)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (tot : a+b+c+d+e=1) (deg : 4*a+3*b+2*c+d=L)
    (hi : L ≤ 8/3) (err : b+d+1.5*(a-3*e)^2 ≤ 0.018)
    (rp : 0 < r) (rr : r^2 = 12) (tp : 0 ≤ t) (small : t^2/0.945 ≤ 0.0007) :
    r*m + t*v + 0.82*(a-3*e)^2 + 0.1315*b - 0.1284*d ≤
    6-L + (e/2.8685 + b/5 + c*(0.501/0.945))*t^2 := by
  obtain ⟨U,R,h,q,g,P,Q,X,Y,Z,re,hu,hr,hh,hb',cm,p,qh,x,y,z,mm,vv⟩ := data
  have pp := outer_charge ha hb hd tot deg hi err re hu hr p rr
  have sp := sq_nonneg t
  have qq : r*Q ≤ 2.8685*h+4.1834*d := by
    apply Dual89.block hh hd (by norm_num) (by norm_num)
    rw [mul_pow,rr]
    linarith only [qh,mul_nonneg hh hd]
  have xx : t*X ≤ 2.8685*(b-h)+(t^2/2.8685)*U := by
    apply Dual89.block (sub_nonneg.mpr hb') hu (by norm_num) (by positivity)
    rw [mul_div_cancel₀ _ (by norm_num : (2.8685:ℝ) ≠ 0)]
    linarith only [mul_le_mul_of_nonneg_left x sp]
  have yy : t*Y ≤ 5*R+(t^2/5)*b := by
    apply Dual89.block hr hb (by norm_num) (by positivity)
    linarith only [mul_le_mul_of_nonneg_left y sp]
  have zz : t*Z ≤ 0.945*d+(t^2/0.945*g^2)*c := by
    apply Dual89.block hd hc (by norm_num) (by positivity)
    rw [← mul_assoc (0.945:ℝ),mul_div_cancel₀ _ (by norm_num : (0.945:ℝ) ≠ 0)]
    linarith only [mul_le_mul_of_nonneg_left z sp]
  have cg := mul_le_mul_of_nonneg_right (nearJoint rp rr cm (by positivity) small) hc
  have extra := mul_nonneg (div_nonneg hr (by norm_num : (0:ℝ) ≤ 2.8685)) sp
  rw [re] at tot pp ⊢
  simp only [div_eq_mul_inv] at xx yy zz cg extra ⊢
  linarith only [pp,qq,xx,yy,zz,cg,mul_le_mul_of_nonneg_left mm rp.le,
    mul_le_mul_of_nonneg_left vv tp,tot,deg,extra]

theorem nearCurve (x : Space) (hx : grade 4 x) (unit : ‖x‖^2 = 1)
    (v : FourCut.Vout x ≤ 0.012) (err : Orbit89.massError x ≤ 0.018)
    (hi : FourCut.occupation x ≤ 8/3) :
    let a := mass first x 0
    let b := mass first x 1
    let c := mass first x 2
    let d := mass first x 3
    let e := mass first x 4
    let u := FourCut.Vout x
    Real.sqrt 12 * FourCut.M x + 2.13*u^2 + 0.82*(a-3*e)^2 + 0.1315*b - 0.1284*d ≤
      6-FourCut.occupation x + (e/2.8685 + b/5 + c*(0.501/0.945))*(2.13*u)^2 := by
  have u : 0 ≤ FourCut.Vout x := Real.sqrt_nonneg _
  have g := nearActual (actual_packet x hx)
    (FourCut.nonneg x 0) (FourCut.nonneg x 1) (FourCut.nonneg x 2) (FourCut.nonneg x 3)
    ((total_mass first x).trans unit) (FourCut.four x hx unit).2.2.1.symm hi err
    (Real.sqrt_pos.mpr (by norm_num)) (Real.sq_sqrt (by norm_num))
    (show 0 ≤ 2.13*FourCut.Vout x by positivity)
    (by rw [div_le_iff₀ (by norm_num)]; linarith only [pow_le_pow_left₀ u v 2])
  dsimp only
  linarith only [g]

end Connect
#check Connect.halfFails
#print axioms Connect.halfFails
#check Connect.nearJoint
#print axioms Connect.nearJoint
#check Connect.nearActual
#print axioms Connect.nearActual
#check Connect.nearCurve
#print axioms Connect.nearCurve
