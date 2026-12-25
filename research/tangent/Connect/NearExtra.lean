import Connect.Near

/- A broader interval for the tilt requires simultaneous reallocation of
both odd weights and an adjusted Lipschitz slope in the singular sector.
All inputs are derived afresh from a single four-form. -/
noncomputable section
namespace Connect
open BFProj Fock16 Holes16 Fields16 DeletionFock16 Purity16 Better
open Paper16 Orbit16 Orbit89 Dual89 Attack91 CPair YangOrbit
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6500000

theorem extraJoint {r q g u : ℝ} (rp : 0 < r) (rr : r^2 = 12)
    (h : Common q g) (lo : 0 ≤ u) (hi : u ≤ 0.0075) :
    r*q + u*g^2 ≤ 4 + 0.512*u := by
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
  have gg : g^2 ≤ 0.512+64*t^2 := by
    linarith only [f,sq_nonneg (i*s-(125/3)*j*t),mul_le_mul_of_nonneg_right ic (sq_nonneg s),
      mul_le_mul_of_nonneg_right (show j^2 ≤ 3/2 by linarith only [ij,sq_nonneg i]) (sq_nonneg t),
      n,sq_nonneg t]
  linarith only [qq,mul_le_mul_of_nonneg_left gg lo,mul_le_mul_of_nonneg_right hi (sq_nonneg t),
    sq_nonneg t]

theorem extraActual {a b c d e m v L r t : ℝ}
    (data : Actual a b c d e m v)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (tot : a+b+c+d+e=1) (deg : 4*a+3*b+2*c+d=L)
    (hi : L ≤ 8/3) (err : b+d+1.5*(a-3*e)^2 ≤ 0.018)
    (rp : 0 < r) (rr : r^2 = 12) (tp : 0 ≤ t) (small : t^2/0.945 ≤ 0.0075) :
    r*m + t*v + 0.82*(a-3*e)^2 + 0.12*b - 0.1117*d ≤
    6-L + (e/2.88 + b/5 + c*(0.512/0.945))*t^2 := by
  obtain ⟨U,R,h,q,g,P,Q,X,Y,Z,re,hu,hr,hh,hb',cm,p,qh,x,y,z,mm,vv⟩ := data
  have pp := outer_charge ha hb hd tot deg hi err re hu hr p rr
  have sp := sq_nonneg t
  have qq : r*Q ≤ 2.88*h+4.1667*d := by
    apply Dual89.block hh hd (by norm_num) (by norm_num)
    rw [mul_pow,rr]
    linarith only [qh,mul_nonneg hh hd]
  have xx : t*X ≤ 2.88*(b-h)+(t^2/2.88)*U := by
    apply Dual89.block (sub_nonneg.mpr hb') hu (by norm_num) (by positivity)
    rw [mul_div_cancel₀ _ (by norm_num : (2.88:ℝ) ≠ 0)]
    linarith only [mul_le_mul_of_nonneg_left x sp]
  have yy : t*Y ≤ 5*R+(t^2/5)*b := by
    apply Dual89.block hr hb (by norm_num) (by positivity)
    linarith only [mul_le_mul_of_nonneg_left y sp]
  have zz : t*Z ≤ 0.945*d+(t^2/0.945*g^2)*c := by
    apply Dual89.block hd hc (by norm_num) (by positivity)
    rw [← mul_assoc (0.945:ℝ),mul_div_cancel₀ _ (by norm_num : (0.945:ℝ) ≠ 0)]
    linarith only [mul_le_mul_of_nonneg_left z sp]
  have cg := mul_le_mul_of_nonneg_right (extraJoint rp rr cm (by positivity) small) hc
  have extra := mul_nonneg (div_nonneg hr (by norm_num : (0:ℝ) ≤ 2.88)) sp
  rw [re] at tot pp ⊢
  simp only [div_eq_mul_inv] at xx yy zz cg extra ⊢
  linarith only [pp,qq,xx,yy,zz,cg,mul_le_mul_of_nonneg_left mm rp.le,
    mul_le_mul_of_nonneg_left vv tp,tot,deg,extra]

theorem extraCurve (x : Space) (hx : grade 4 x) (unit : ‖x‖^2 = 1)
    (v : FourCut.Vout x ≤ 0.04) (err : Orbit89.massError x ≤ 0.018)
    (hi : FourCut.occupation x ≤ 8/3) :
    let a := mass first x 0
    let b := mass first x 1
    let c := mass first x 2
    let d := mass first x 3
    let e := mass first x 4
    let u := FourCut.Vout x
    Real.sqrt 12 * FourCut.M x + 2.1*u^2 + 0.82*(a-3*e)^2 + 0.12*b - 0.1117*d ≤
      6-FourCut.occupation x + (e/2.88 + b/5 + c*(0.512/0.945))*(2.1*u)^2 := by
  have u : 0 ≤ FourCut.Vout x := Real.sqrt_nonneg _
  have g := extraActual (actual_packet x hx)
    (FourCut.nonneg x 0) (FourCut.nonneg x 1) (FourCut.nonneg x 2) (FourCut.nonneg x 3)
    ((total_mass first x).trans unit) (FourCut.four x hx unit).2.2.1.symm hi err
    (Real.sqrt_pos.mpr (by norm_num)) (Real.sq_sqrt (by norm_num))
    (show 0 ≤ 2.1*FourCut.Vout x by positivity)
    (by rw [div_le_iff₀ (by norm_num)]; linarith only [pow_le_pow_left₀ u v 2])
  dsimp only
  linarith only [g]

theorem extraPrice {a b c d e t v m : ℝ} (b0 : 0 ≤ b) (d0 : 0 ≤ d)
    (t0 : 0 ≤ t) (v2 : v^2 ≤ 0.0016) (m0 : 0 ≤ m)
    (total : a+b+c+d+e=1) (bal : e = a-1/3+(t+b-d)/2)
    (top : 12*m^2 ≤ (10/3+t)^2)
    (close : (10/3+t)^2/12 - m^2 ≤ 0.000123 + v^2/2)
    (charge : Real.sqrt 12*m + 2.1*v^2 + 0.82*(a-3*e)^2 + 0.12*b - 0.1117*d ≤
      10/3+t+(e/2.88 + b/5 + c*(0.512/0.945))*(2.1*v)^2) :
    0.555*(1.043*v^2+0.57*(a-3*e)^2+0.119*b-0.1117*d-0.0033*t) ≤
      (10/3+t)^2/12 - m^2 := by
  let r := a-3*e
  let k : ℝ := 2.1^2*(0.512/0.945-0.5/2.88)
  have cut : 2.1^2*(e/2.88+b/5+c*(0.512/0.945)) ≤ 1.052+k*r+2.01*t+0.52*b := by
    unfold r k
    ring_nf
    linarith only [bal,total,t0,b0,d0]
  have z := sq_nonneg v
  have mix : k*r*v^2 ≤ 0.25*r^2 + 0.005*v^2 := by
    have q := sq_nonneg (r - k/0.5*v^2)
    unfold k at q ⊢
    linarith only [q,mul_le_mul_of_nonneg_right v2 z,z]
  have tilted : 1.043*v^2+0.57*r^2+0.119*b-0.1117*d-0.0033*t ≤
      10/3+t-Real.sqrt 12*m := by
    change Real.sqrt 12*m + 2.1*v^2 + 0.82*r^2 + 0.12*b - 0.1117*d ≤ _ at charge
    linarith only [mul_le_mul_of_nonneg_right cut z,charge,mix,
      mul_le_mul_of_nonneg_left v2 b0,mul_le_mul_of_nonneg_left v2 t0,b0,t0]
  have root : (Real.sqrt 12*m)^2 = 12*m^2 := by rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 12)]
  have big : 3.33 ≤ Real.sqrt 12*m := by
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) m0)
    linarith only [root,close,t0,sq_nonneg t,v2]
  have nn : 0 ≤ 10/3+t-Real.sqrt 12*m := by
    apply sub_nonneg.mpr
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [top,root]
  have f : 12*0.555 ≤ 10/3+t+Real.sqrt 12*m := by linarith only [big,t0]
  change 0.555*(1.043*v^2+0.57*r^2+0.119*b-0.1117*d-0.0033*t) ≤ _
  linarith only [root,tilted,mul_le_mul_of_nonneg_right f nn]

theorem extraSigned {a b d e t : ℝ} (b0 : 0 ≤ b) (d0 : 0 ≤ d)
    (t0 : 0 ≤ t) (odd : t+b+d ≤ 0.0051)
    (bal : e = a-1/3+(t+b-d)/2) :
    (8/3+64/45+0.8)*(a-1/2)^2 + 4/3*a*(b-d+t) - 2/3*t ≤
      2.8*(a-3*e)^2 + 0.684*b - 0.649*d + 0.017*t := by
  let r := a-3*e
  let q := b-d+t
  have e1 : a-1/2 = -r/2-3*q/4 := by unfold r q;linarith only [bal]
  have h : (8/3+64/45+0.8)*(a-1/2)^2 + 4/3*a*(b-d+t) - 2/3*t =
      (55/45)*r^2 + 3*r*q + 1.75*q^2 + (2/3)*(b-d) := by
    have a1 : a = 1/2-r/2-3*q/4 := by linarith only [e1]
    change _ + 4/3*a*q - _ = _
    rw [e1]
    linear_combination 4/3*q*a1
  have q2 : q^2 ≤ 0.0051*(t+b+d) := by
    unfold q
    linarith only [mul_le_mul_of_nonneg_right odd (add_nonneg (add_nonneg t0 b0) d0),
      mul_nonneg (add_nonneg t0 b0) d0]
  rw [h]
  change _ ≤ 2.8*r^2 + 0.684*b - 0.649*d + 0.017*t
  linarith only [q2,sq_nonneg (r-q),sq_nonneg r,b0,d0,t0]

theorem extraPay {a b d e t v F G D W E : ℝ}
    (t0 : 0 ≤ t) (small : t ≤ 0.000133)
    (s : (8/3+64/45+0.8)*(a-1/2)^2 + 4/3*a*(b-d+t) - 2/3*t ≤
      2.8*(a-3*e)^2 + 0.684*b - 0.649*d + 0.017*t)
    (b0 : 0 ≤ b) (d0 : 0 ≤ d)
    (cost : 0.555*(1.043*v^2+0.57*(a-3*e)^2+0.119*b-0.1117*d-0.0033*t) ≤ F)
    (proj : F ≤ G+v^2/2)
    (link : G = 31/27 + 8*t/9 + 5*t^2/24 - W)
    (dist : D = 8/9*t) (challenge : 31/27 ≤ W)
    (pay : E ≤ 31/27-W+t^2/30+2*t/9+(8/3+64/45)*(a-1/2)^2+
      4/3*a*(b-d+t)+v^2-0.4*F) : E + 0.8*(a-1/2)^2 ≤ 11.05*D := by
  have h : E + 0.8*(a-1/2)^2 ≤ 11*G+0.04*t := by
    linarith only [s,link,cost,proj,pay,b0,d0,sq_nonneg (a-3*e),sq_nonneg v,sq_nonneg t,t0]
  linarith only [h,link,dist,challenge,mul_le_mul_of_nonneg_right small t0,t0]

open FourCut
theorem extraFrame (y : Space) (hy : grade 4 y) (n : ‖y‖^2 = 1)
    (tr : ∑ i, CPair.occ y i ^ 2 = 56/27) (hi : FourCut.occupation y ≤ 8/3)
    {D : ℝ} (dist : D = (8/9)*(8/3-FourCut.occupation y))
    (challenge : 31/27 ≤ CPair.wt (CPair.coeff y))
    (small : D ≤ 1/8500) :
    error y + 0.8*(mass first y 0-1/2)^2 ≤ 11.05*D ∧ 0.529 ≤ ‖shrink y‖^2 := by
  let B := 27*(31/27-CPair.wt (CPair.coeff y))+(224/9)*(8/3-FourCut.occupation y)
  have b : B = 27*(31/27-CPair.wt (CPair.coeff y))+(224/9)*(8/3-FourCut.occupation y) := rfl
  have tight : B ≤ 0.003295 := by linarith only [b,dist,small,challenge]
  have lo : 2.653 ≤ FourCut.occupation y := by linarith only [dist,small]
  obtain ⟨hl,_,deg,w,q,_,top⟩ := four y hy n
  obtain ⟨pay,_,_,chargeV,_,cost⟩ := wide_pre y hy n hi lo b (by linarith only [tight])
  have t0 := sub_nonneg.mpr hi
  have t : 8/3-FourCut.occupation y ≤ 0.000133 := by linarith only [small,dist]
  have g : slack y ≤ 0.000123 := by linarith only [pay,tight,t0]
  have me : massError y + (8/3-FourCut.occupation y) ≤ 0.0051 := by linarith only [cost,tight]
  have delta : (6-FourCut.occupation y)^2/12 - M y^2 ≤ slack y + Vout y^2/2 := by
    unfold slack Dual89.cap
    linarith only [q,w]
  have range : Vout y ^ 2 ≤ 0.0016 := by linarith only [chargeV,pay,tight,t,t0]
  have v : Vout y ≤ 0.04 := le_of_sq_le_sq (by linarith only [range]) (by norm_num)
  have charge := extraCurve y hy n v (by linarith only [me,t0]) hi
  dsimp only at charge
  have total := total_mass first y
  rw [n] at total
  have bal : mass first y 4 = mass first y 0-1/3+
      (8/3-FourCut.occupation y+mass first y 1-mass first y 3)/2 := by linarith only [total,deg]
  have eq : 10/3+(8/3-FourCut.occupation y) = 6-FourCut.occupation y := by ring
  have lc := extraPrice (nonneg y 1) (nonneg y 3) t0 range (show 0 ≤ M y from norm_nonneg _)
    total bal (by rw [eq]; exact top) (by rw [eq];linarith only [delta,g]) (by rw [eq];exact charge)
  rw [eq] at lc
  have odd : 8/3-FourCut.occupation y+mass first y 1+mass first y 3 ≤ 0.0051 := by
    unfold massError at me
    linarith only [me,sq_nonneg (mass first y 0-3*mass first y 4)]
  have sign := extraSigned (nonneg y 1) (nonneg y 3) t0 odd bal
  have link : slack y = 31/27+8*(8/3-FourCut.occupation y)/9+5*(8/3-FourCut.occupation y)^2/24-
      CPair.wt (CPair.coeff y) := by unfold slack Dual89.cap; ring
  constructor
  · apply extraPay t0 t sign (nonneg y 1) (nonneg y 3) lc delta link dist challenge
    have id := ledger y hy n tr
    rw [totalCost,incident_eq _ (shrink_grade hy),Orbit89.excess,spread_exact y hy n tr,topCost,required] at id
    unfold error
    linarith only [id,show 0 ≤ vectorError y from sq_nonneg _]
  · have limit := wide_charge y hy n hi lo b (by linarith only [tight])
    have m : (mass first y 0-1/2)^2 ≤ 0.0295^2 := by
      linarith only [limit,nonneg y 1,nonneg y 3,t0,tight]
    rw [shrink_norm,n]
    linarith only [le_of_sq_le_sq m (by norm_num : (0:ℝ) ≤ 0.0295)]
theorem extraModel (x : Input) (n : ∑ i, ‖x i‖^2 = 1)
    {D : ℝ} (pos : 0 ≤ D) (small : D ≤ 1/8500)
    (e : error (load x)+0.8*(mass first (load x) 0-1/2)^2 ≤ 11.05*D)
    (nn : 0.529 ≤ ‖shrink (load x)‖^2) :
    ∃ (U : Matrix10) (r : ℂ), Unitary16.Unitary U ∧
       ‖shrink (load (Cut16.move U x))‖^2 = ‖shrink (load x)‖^2 ∧
       ‖shrink (load (Cut16.move U x))-YangOrbit.representative r‖^2 ≤ 303*D := by
  let y := shrink (load x)
  let w := mask y
  let t := mass first (load x) 0-1/2
  have en : ‖y‖^2 = 5/9-8/9*t := by unfold y t;rw [shrink_norm,load_norm,n];ring
  have u : 11.05 ≤ 19.93*‖y‖^2 + 6800*t^2 := by
    rw [en]
    linarith only [sq_nonneg (t-19.93*4/(9*6800))]
  have e1 : error (load x) ≤ 19.93*D*‖y‖^2 := by
    change error _ + 0.8*t^2 ≤ _ at e
    linarith only [e,mul_le_mul_of_nonneg_right u pos,mul_le_mul_of_nonneg_right small (sq_nonneg t)]
  have gp : 0 < ‖y‖^2 := lt_of_lt_of_le (by norm_num) nn
  have cap : 22/3*error (load x) ≤ 0.0326*(‖y‖^2)^2 := by
    change 0.529 ≤ ‖y‖^2 at nn
    linarith only [e1,mul_le_mul_of_nonneg_right small gp.le,mul_le_mul_of_nonneg_right nn gp.le,gp]
  have hw : Alt w := mask_alt y
  obtain ⟨c,h⟩ := approx_weighted hw (shrink_grade (load_grade x)) (mask_pair y)
  obtain ⟨U,d,hu,nd,sw,hd,keep,et,en'⟩ := nearTransport x w hw (mask_cross _) c
  have ub : 8/5*(∑ i, d i^2)^2 - ‖weightedSquare d‖^2 ≤ 0.0326*(∑ i, d i^2)^2 := by
    rw [sw,weightedSquare,en']
    exact square_charge x cap gp
  obtain ⟨r,dist⟩ := flat_distance_small (shrink (load (Cut16.move U x))) d hd nd c 0.612 0.0326
    (by norm_num) (by norm_num) (by norm_num) ub
  rw [sw,et,en'] at dist
  refine ⟨U,r,hu,keep,?_⟩
  apply le_of_mul_le_mul_left _ gp
  have id : 9/5*(‖y‖^2)^2 - CPair.wt w = error (load x) := mask_defect _
  rw [id] at h
  linarith only [mul_le_mul_of_nonneg_left dist gp.le,h,e1,mul_nonneg pos gp.le]

theorem extraObtain (x : Input) (n : ∑ i, ‖x i‖^2 = 1) (p : P₁ x = 7/54)
    (q : 89 ≤ 972*P₂ x) (small : distanceSq x ≤ 1/8500) :
    ∃ (U : Matrix10) (r : ℂ), Unitary16.Unitary U ∧
       (mass first (load (Cut16.move U x)) 0-1/2)^2 ≤ 8*distanceSq x ∧
       ‖shrink (load (Cut16.move U x))-YangOrbit.representative r‖^2 ≤ 303*distanceSq x := by
  obtain ⟨R,hr,hx,ny,_,_,_,tr,w,_,l⟩ := frame x n
  let y := Cut16.move R x
  have v := variance x n p
  have hi : FourCut.occupation (load y) ≤ 8/3 := l.trans_le v.2
  have dist : distanceSq x = 8/9*(8/3-FourCut.occupation (load y)) := by
    unfold y;rw [v.1,l]
  have ch : 31/27 ≤ CPair.wt (CPair.coeff (load y)) := by
    unfold y;linarith only [Attack91.score x n p,q,w]
  obtain ⟨e,nn⟩ := extraFrame _ hx ny (by rw [tr,p];norm_num) hi dist ch small
  have nn' := (Cut16.norm_preserved R hr x).trans n
  obtain ⟨U,r,hu,keep,h⟩ := extraModel y nn' (by linarith only [hi,dist]) small e nn
  refine ⟨comp U R,r,comp_unitary _ _ hu hr,?_⟩
  rw [move_comp]
  refine ⟨?_,h⟩
  have j := wide_charge _ hx ny hi (by linarith only [dist,small]) (B:=28*distanceSq x + 31 - 27*CPair.wt (CPair.coeff (load y)))
    (by linarith only [dist]) (by linarith only [small,ch])
  rw [shrink_norm,shrink_norm,load_norm,Cut16.norm_preserved U hu y,←load_norm] at keep
  have ma : mass first (load (Cut16.move U y)) 0 = mass first (load y) 0 := by linarith only [keep]
  change (mass first (load (Cut16.move U y)) 0 - 1/2)^2 ≤ _
  rw [ma]
  linarith only [hi,j,ch,FourCut.nonneg (load y) 1,FourCut.nonneg (load y) 3,dist]

theorem extraChallenge (x : Input) (n : ∑ i, ‖x i‖^2 = 1) (p : P₁ x = 7/54)
    (q : 89 ≤ 972*P₂ x) (small : distanceSq x ≤ 1/8500) :
    ∃ U : Matrix10, Unitary16.Unitary U ∧
      (∑ i, ‖Cut16.move U x i - starState i‖^2) ≤ 960*distanceSq x :=
  nearLift x n (H:=271) (Finset.sum_nonneg fun _ _ => sq_nonneg _) (extraObtain x n p q small)
    (by linarith only [small]) (by linarith only [small]) (by norm_num)

end Connect
#check Connect.extraJoint
#print axioms Connect.extraJoint
#check Connect.extraActual
#print axioms Connect.extraActual
#check Connect.extraCurve
#print axioms Connect.extraCurve
#check Connect.extraPrice
#print axioms Connect.extraPrice
#check Connect.extraSigned
#print axioms Connect.extraSigned
#check Connect.extraPay
#print axioms Connect.extraPay
#check Connect.extraFrame
#print axioms Connect.extraFrame
#check Connect.extraModel
#print axioms Connect.extraModel
#check Connect.extraObtain
#print axioms Connect.extraObtain
#check Connect.extraChallenge
#print axioms Connect.extraChallenge
