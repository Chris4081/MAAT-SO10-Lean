import FourthCheck.Floor
import Fourth
noncomputable section
namespace MAAT.Fock.Cap.AB
open MAAT.Cone MAAT.Heavy MAAT.Fock.Tail MAAT.Fock.Cut MAAT.Fock.Rigidity MAAT.Fermion
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192

lemma split4 (X : Four) (hm : 0 < en (core X)) (hz : 0 < Z X) :
    br (oct0 (C X)) (core X) / Real.sqrt (en (core X)) ≤ 1.143*N (C X) ∨
    ((Z X-be X)/Real.sqrt (Z X))^2 ≤ 5.404*N (C X)*N (F X) := by
  by_cases h : 0<N (C X)
  · by_cases j : br (oct0 (C X)) (core X)/Real.sqrt (en (core X)) ≤ 1.143*N (C X)
    · exact Or.inl j
    right
    rw [div_pow, Real.sq_sqrt hz.le,div_le_iff₀ hz,show Z X-be X=cfv X by linarith only [band_add X]]
    exact direct_filter X _ _ (Real.sq_sqrt hm.le)
      (div_mul_cancel₀ _ (Real.sqrt_pos.mpr hm).ne') hm h
      ((le_of_not_ge j).trans (le_abs_self _))
  left
  have k : 3*br (oct0 (C X)) (core X)^2 ≤ 4*N (C X)^2*en (core X) := middle X
  have j := le_antisymm (le_of_not_gt h) (nn (C X))
  rw [j] at k ⊢
  have f : br (oct0 (C X)) (core X)=0 := by
    apply sq_eq_zero_iff.mp
    linarith only [k,sq_nonneg (br (oct0 (C X)) (core X))]
  rw [f,zero_div,mul_zero]

/-- A weighted supporting line, retaining the shared B costs. -/
lemma support_low4 {a b c d e U R h x y z u v w : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hu : 0 ≤ U) (hr : 0 ≤ R) (he : U+R=e)
    (hi : 0 ≤ h) (hl : h ≤ b)
    (hx : x^2 ≤ 4*a*U) (hy : y^2 ≤ 4*d*h) (hz : 3*z^2 ≤ 4*c^2)
    (hq : u^2 ≤ 4*U*(b-h)) (hrem : v^2 ≤ 4*b*R) (hw : w^2 ≤ 6*c*d)
    (cut : z ≤ 1.143*c ∨ w^2 ≤ 5.404*c*d) :
    x+y+z+0.22*(u+v+w) ≤ 2.06782*(a+b+c+d+e) - 0.3926825*(4*a+3*b+2*c+d) := by
  have jo := (CoupledAB.joint b d 1 U (0.22^2*R) (0.22^2) h y (0.22*u)
    (0.22^2*v) (by linarith only [hy]) (by linarith only [hq]) (by linarith only [hrem])
    (by linarith only [hd]) (by positivity) hi hl).1
  have xx : x ≤ 0.4970418*a+U*10000000/4970418 := by
    by_contra! h
    linarith only [hx,mul_pos (sub_pos.mpr h) (show 0 < x+(0.4970418*a+U*10000000/4970418) by
      linarith only [h,ha,hu]),sq_nonneg (0.4970418*a-U*10000000/4970418)]
  have yy : y+0.22*u ≤ 0.8663175*b+(d+0.22^2*U)*10000000/8663175 := by
    by_contra! h
    have e := mul_pos (sub_pos.mpr h) (show 0 < (y+0.22*u)+(0.8663175*b+(d+0.22^2*U)*10000000/8663175) by
      linarith only [h,hb,hd,hu])
    linarith only [jo,e,sq_nonneg (0.8663175*b-(d+0.22^2*U)*10000000/8663175)]
  have zz : z ≤ 1.155*c := by
    by_contra! h
    linarith only [hz,mul_pos (sub_pos.mpr h) (show 0 < z+1.155*c by linarith only [hc,h]),sq_nonneg c]
  have vv : 0.22*v ≤ 0.0234068*b+0.22^2*10000000/234068*R := by
    by_contra! h
    linarith only [hrem,mul_pos (sub_pos.mpr h) (show 0 < 0.22*v+(0.0234068*b+0.22^2*10000000/234068*R) by
      linarith only [h,hb,hr]),sq_nonneg (0.0234068*b-0.22^2*10000000/234068*R)]
  rcases cut with kz|kw
  · have ww : 0.22*w ≤ (1.28241-1.143)*c+0.520778*d := by
      by_contra! h
      have m := mul_pos (sub_pos.mpr h) (show 0 < 0.22*w+((1.28241-1.143)*c+0.520778*d) by
        linarith only [h,hc,hd])
      linarith only [hw,m,sq_nonneg ((1.28241-1.143)*c-0.520778*d),mul_nonneg hc hd]
    linarith only [xx,yy,kz,vv,ww,ha,hb,hc,hd,hu,hr,he]
  · have ww : 0.22*w ≤ (1.28241-1.155)*c+0.520778*d := by
      by_contra! h
      have m := mul_pos (sub_pos.mpr h) (show 0 < 0.22*w+((1.28241-1.155)*c+0.520778*d) by
        linarith only [h,hc,hd])
      linarith only [kw,m,sq_nonneg ((1.28241-1.155)*c-0.520778*d),mul_nonneg hc hd]
    linarith only [xx,yy,zz,vv,ww,ha,hb,hc,hd,hu,hr,he]

lemma combine_low4 {a b c d e M Z x y z s U R h q r : ℝ} (P : Parts a b c d e M Z x y s U R h q r)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hm : 0 < M) (hz : 0 < Z) (hg : 3*z^2 ≤ 4*c^2*M) (he : x+y+z=M)
    (cut : z/Real.sqrt M ≤ 1.143*c ∨ ((Z-s)/Real.sqrt Z)^2 ≤ 5.404*c*d) :
    Real.sqrt M+0.22*Real.sqrt Z ≤ 2.06782*(a+b+c+d+e) - 0.3926825*(4*a+3*b+2*c+d) := by
  obtain ⟨hu,hr,er,pr,hi,hl,hp,hq,hrem,add,hw,_⟩ := P
  let m := Real.sqrt M
  let t := Real.sqrt Z
  have pm : 0 < m := Real.sqrt_pos.mpr hm
  have pt : 0 < t := Real.sqrt_pos.mpr hz
  have mm : m^2=M := Real.sq_sqrt hm.le
  have tt : t^2=Z := Real.sq_sqrt hz.le
  have l := support_low4 (x:=x/m) (y:=y/m) (z:=z/m) (u:=q/t) (v:=r/t) (w:=(Z-s)/t)
    ha hb hc hd hu hr er hi hl
    (by rw [div_pow,mm,div_le_iff₀ hm];linarith only [pr])
    (by rw [div_pow,mm,div_le_iff₀ hm];linarith only [hp])
    (by rw [div_pow,mm,← mul_div_assoc,div_le_iff₀ hm];exact hg)
    (by rw [div_pow,tt,div_le_iff₀ hz];linarith only [hq])
    (by rw [div_pow,tt,div_le_iff₀ hz];exact hrem)
    (by rw [div_pow,tt,div_le_iff₀ hz];exact hw) cut
  rw [← add_div,← add_div,← add_div,← add_div,he,← add,add_sub_cancel,
      show M/m=m by rw [← mm];field_simp,show Z/t=t by rw [← tt];field_simp] at l
  exact l

theorem weighted_low4 (X : Four) (n : N X=1) (hm : 0 < en (core X)) (hz : 0 < Z X) :
    Real.sqrt (en (core X))+0.22*Real.sqrt (Z X) ≤ 2.06782-0.3926825*Cut.H X := by
  obtain ⟨U,R,h,q,r,w⟩ := parts_nonzero X hm
  have k : ax X+bf X+br (oct0 (C X)) (core X)=en (core X) := by
    rw [ax,bf,← br_add,← br_add,← expansion4 X];rfl
  have u := combine_low4 w (nn _) (nn _) (nn _) (nn _) hm hz (middle X) k (split4 X hm hz)
  obtain ⟨a,b,_,l⟩ := totals X
  unfold massAt at a b l
  unfold A B C F E at u
  linarith only [a,b,l,u,n]


/-- A weighted supporting line, retaining the shared B costs. -/
lemma support_mid4 {a b c d e U R h x y z u v w : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hu : 0 ≤ U) (hr : 0 ≤ R) (he : U+R=e)
    (hi : 0 ≤ h) (hl : h ≤ b)
    (hx : x^2 ≤ 4*a*U) (hy : y^2 ≤ 4*d*h) (hz : 3*z^2 ≤ 4*c^2)
    (hq : u^2 ≤ 4*U*(b-h)) (hrem : v^2 ≤ 4*b*R) (hw : w^2 ≤ 6*c*d)
    (cut : z ≤ 1.143*c ∨ w^2 ≤ 5.404*c*d) :
    x+y+z+0.30*(u+v+w) ≤ 2.23563*(a+b+c+d+e) - 0.4416449*(4*a+3*b+2*c+d) := by
  have jo := (CoupledAB.joint b d 1 U (0.30^2*R) (0.30^2) h y (0.30*u)
    (0.30^2*v) (by linarith only [hy]) (by linarith only [hq]) (by linarith only [hrem])
    (by linarith only [hd]) (by positivity) hi hl).1
  have xx : x ≤ 0.4690033*a+U*10000000/4690033 := by
    by_contra! h
    linarith only [hx,mul_pos (sub_pos.mpr h) (show 0 < x+(0.4690033*a+U*10000000/4690033) by
      linarith only [h,ha,hu]),sq_nonneg (0.4690033*a-U*10000000/4690033)]
  have yy : y+0.30*u ≤ 0.8703903*b+(d+0.30^2*U)*10000000/8703903 := by
    by_contra! h
    have e := mul_pos (sub_pos.mpr h) (show 0 < (y+0.30*u)+(0.8703903*b+(d+0.30^2*U)*10000000/8703903) by
      linarith only [h,hb,hd,hu])
    linarith only [jo,e,sq_nonneg (0.8703903*b-(d+0.30^2*U)*10000000/8703903)]
  have zz : z ≤ 1.155*c := by
    by_contra! h
    linarith only [hz,mul_pos (sub_pos.mpr h) (show 0 < z+1.155*c by linarith only [hc,h]),sq_nonneg c]
  have vv : 0.30*v ≤ 0.040258*b+0.30^2*1000000/40258*R := by
    by_contra! h
    linarith only [hrem,mul_pos (sub_pos.mpr h) (show 0 < 0.30*v+(0.040258*b+0.30^2*1000000/40258*R) by
      linarith only [h,hb,hr]),sq_nonneg (0.040258*b-0.30^2*1000000/40258*R)]
  rcases cut with kz|kw
  · have ww : 0.30*w ≤ (1.35230-1.143)*c+0.6450282*d := by
      by_contra! h
      have m := mul_pos (sub_pos.mpr h) (show 0 < 0.30*w+((1.35230-1.143)*c+0.6450282*d) by
        linarith only [h,hc,hd])
      linarith only [hw,m,sq_nonneg ((1.35230-1.143)*c-0.6450282*d),mul_nonneg hc hd]
    linarith only [xx,yy,kz,vv,ww,ha,hb,hc,hd,hu,hr,he]
  · have ww : 0.30*w ≤ (1.35230-1.155)*c+0.6450282*d := by
      by_contra! h
      have m := mul_pos (sub_pos.mpr h) (show 0 < 0.30*w+((1.35230-1.155)*c+0.6450282*d) by
        linarith only [h,hc,hd])
      linarith only [kw,m,sq_nonneg ((1.35230-1.155)*c-0.6450282*d),mul_nonneg hc hd]
    linarith only [xx,yy,zz,vv,ww,ha,hb,hc,hd,hu,hr,he]

lemma combine_mid4 {a b c d e M Z x y z s U R h q r : ℝ} (P : Parts a b c d e M Z x y s U R h q r)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hm : 0 < M) (hz : 0 < Z) (hg : 3*z^2 ≤ 4*c^2*M) (he : x+y+z=M)
    (cut : z/Real.sqrt M ≤ 1.143*c ∨ ((Z-s)/Real.sqrt Z)^2 ≤ 5.404*c*d) :
    Real.sqrt M+0.30*Real.sqrt Z ≤ 2.23563*(a+b+c+d+e) - 0.4416449*(4*a+3*b+2*c+d) := by
  obtain ⟨hu,hr,er,pr,hi,hl,hp,hq,hrem,add,hw,_⟩ := P
  let m := Real.sqrt M
  let t := Real.sqrt Z
  have pm : 0 < m := Real.sqrt_pos.mpr hm
  have pt : 0 < t := Real.sqrt_pos.mpr hz
  have mm : m^2=M := Real.sq_sqrt hm.le
  have tt : t^2=Z := Real.sq_sqrt hz.le
  have l := support_mid4 (x:=x/m) (y:=y/m) (z:=z/m) (u:=q/t) (v:=r/t) (w:=(Z-s)/t)
    ha hb hc hd hu hr er hi hl
    (by rw [div_pow,mm,div_le_iff₀ hm];linarith only [pr])
    (by rw [div_pow,mm,div_le_iff₀ hm];linarith only [hp])
    (by rw [div_pow,mm,← mul_div_assoc,div_le_iff₀ hm];exact hg)
    (by rw [div_pow,tt,div_le_iff₀ hz];linarith only [hq])
    (by rw [div_pow,tt,div_le_iff₀ hz];exact hrem)
    (by rw [div_pow,tt,div_le_iff₀ hz];exact hw) cut
  rw [← add_div,← add_div,← add_div,← add_div,he,← add,add_sub_cancel,
      show M/m=m by rw [← mm];field_simp,show Z/t=t by rw [← tt];field_simp] at l
  exact l

theorem weighted_mid4 (X : Four) (n : N X=1) (hm : 0 < en (core X)) (hz : 0 < Z X) :
    Real.sqrt (en (core X))+0.30*Real.sqrt (Z X) ≤ 2.23563-0.4416449*Cut.H X := by
  obtain ⟨U,R,h,q,r,w⟩ := parts_nonzero X hm
  have k : ax X+bf X+br (oct0 (C X)) (core X)=en (core X) := by
    rw [ax,bf,← br_add,← br_add,← expansion4 X];rfl
  have u := combine_mid4 w (nn _) (nn _) (nn _) (nn _) hm hz (middle X) k (split4 X hm hz)
  obtain ⟨a,b,_,l⟩ := totals X
  unfold massAt at a b l
  unfold A B C F E at u
  linarith only [a,b,l,u,n]


/-- A weighted supporting line, retaining the shared B costs. -/
lemma support_high4 {a b c d e U R h x y z u v w : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hu : 0 ≤ U) (hr : 0 ≤ R) (he : U+R=e)
    (hi : 0 ≤ h) (hl : h ≤ b)
    (hx : x^2 ≤ 4*a*U) (hy : y^2 ≤ 4*d*h) (hz : 3*z^2 ≤ 4*c^2)
    (hq : u^2 ≤ 4*U*(b-h)) (hrem : v^2 ≤ 4*b*R) (hw : w^2 ≤ 6*c*d)
    (cut : z ≤ 1.143*c ∨ w^2 ≤ 5.404*c*d) :
    x+y+z+0.39*(u+v+w) ≤ 2.42164*(a+b+c+d+e) - 0.4941892*(4*a+3*b+2*c+d) := by
  have jo := (CoupledAB.joint b d 1 U (0.39^2*R) (0.39^2) h y (0.39*u)
    (0.39^2*v) (by linarith only [hy]) (by linarith only [hq]) (by linarith only [hrem])
    (by linarith only [hd]) (by positivity) hi hl).1
  have xx : x ≤ 0.4448383*a+U*10000000/4448383 := by
    by_contra! h
    linarith only [hx,mul_pos (sub_pos.mpr h) (show 0 < x+(0.4448383*a+U*10000000/4448383) by
      linarith only [h,ha,hu]),sq_nonneg (0.4448383*a-U*10000000/4448383)]
  have yy : y+0.39*u ≤ 0.8762176*b+(d+0.39^2*U)*10000000/8762176 := by
    by_contra! h
    have e := mul_pos (sub_pos.mpr h) (show 0 < (y+0.39*u)+(0.8762176*b+(d+0.39^2*U)*10000000/8762176) by
      linarith only [h,hb,hd,hu])
    linarith only [jo,e,sq_nonneg (0.8762176*b-(d+0.39^2*U)*10000000/8762176)]
  have zz : z ≤ 1.155*c := by
    by_contra! h
    linarith only [hz,mul_pos (sub_pos.mpr h) (show 0 < z+1.155*c by linarith only [hc,h]),sq_nonneg c]
  have vv : 0.39*v ≤ 0.0628098*b+0.39^2*10000000/628098*R := by
    by_contra! h
    linarith only [hrem,mul_pos (sub_pos.mpr h) (show 0 < 0.39*v+(0.0628098*b+0.39^2*10000000/628098*R) by
      linarith only [h,hb,hr]),sq_nonneg (0.0628098*b-0.39^2*10000000/628098*R)]
  rcases cut with kz|kw
  · have ww : 0.39*w ≤ (1.43322-1.143)*c+0.7861368*d := by
      by_contra! h
      have m := mul_pos (sub_pos.mpr h) (show 0 < 0.39*w+((1.43322-1.143)*c+0.7861368*d) by
        linarith only [h,hc,hd])
      linarith only [hw,m,sq_nonneg ((1.43322-1.143)*c-0.7861368*d),mul_nonneg hc hd]
    linarith only [xx,yy,kz,vv,ww,ha,hb,hc,hd,hu,hr,he]
  · have ww : 0.39*w ≤ (1.43322-1.155)*c+0.7861368*d := by
      by_contra! h
      have m := mul_pos (sub_pos.mpr h) (show 0 < 0.39*w+((1.43322-1.155)*c+0.7861368*d) by
        linarith only [h,hc,hd])
      linarith only [kw,m,sq_nonneg ((1.43322-1.155)*c-0.7861368*d),mul_nonneg hc hd]
    linarith only [xx,yy,zz,vv,ww,ha,hb,hc,hd,hu,hr,he]

lemma combine_high4 {a b c d e M Z x y z s U R h q r : ℝ} (P : Parts a b c d e M Z x y s U R h q r)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hm : 0 < M) (hz : 0 < Z) (hg : 3*z^2 ≤ 4*c^2*M) (he : x+y+z=M)
    (cut : z/Real.sqrt M ≤ 1.143*c ∨ ((Z-s)/Real.sqrt Z)^2 ≤ 5.404*c*d) :
    Real.sqrt M+0.39*Real.sqrt Z ≤ 2.42164*(a+b+c+d+e) - 0.4941892*(4*a+3*b+2*c+d) := by
  obtain ⟨hu,hr,er,pr,hi,hl,hp,hq,hrem,add,hw,_⟩ := P
  let m := Real.sqrt M
  let t := Real.sqrt Z
  have pm : 0 < m := Real.sqrt_pos.mpr hm
  have pt : 0 < t := Real.sqrt_pos.mpr hz
  have mm : m^2=M := Real.sq_sqrt hm.le
  have tt : t^2=Z := Real.sq_sqrt hz.le
  have l := support_high4 (x:=x/m) (y:=y/m) (z:=z/m) (u:=q/t) (v:=r/t) (w:=(Z-s)/t)
    ha hb hc hd hu hr er hi hl
    (by rw [div_pow,mm,div_le_iff₀ hm];linarith only [pr])
    (by rw [div_pow,mm,div_le_iff₀ hm];linarith only [hp])
    (by rw [div_pow,mm,← mul_div_assoc,div_le_iff₀ hm];exact hg)
    (by rw [div_pow,tt,div_le_iff₀ hz];linarith only [hq])
    (by rw [div_pow,tt,div_le_iff₀ hz];exact hrem)
    (by rw [div_pow,tt,div_le_iff₀ hz];exact hw) cut
  rw [← add_div,← add_div,← add_div,← add_div,he,← add,add_sub_cancel,
      show M/m=m by rw [← mm];field_simp,show Z/t=t by rw [← tt];field_simp] at l
  exact l

theorem weighted_high4 (X : Four) (n : N X=1) (hm : 0 < en (core X)) (hz : 0 < Z X) :
    Real.sqrt (en (core X))+0.39*Real.sqrt (Z X) ≤ 2.42164-0.4941892*Cut.H X := by
  obtain ⟨U,R,h,q,r,w⟩ := parts_nonzero X hm
  have k : ax X+bf X+br (oct0 (C X)) (core X)=en (core X) := by
    rw [ax,bf,← br_add,← br_add,← expansion4 X];rfl
  have u := combine_high4 w (nn _) (nn _) (nn _) (nn _) hm hz (middle X) k (split4 X hm hz)
  obtain ⟨a,b,_,l⟩ := totals X
  unfold massAt at a b l
  unfold A B C F E at u
  linarith only [a,b,l,u,n]


end MAAT.Fock.Cap.AB
