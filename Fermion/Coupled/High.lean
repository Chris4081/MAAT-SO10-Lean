import Coupled.Weight
noncomputable section
namespace MAAT.Fock.Cap.AB
open MAAT.Cone MAAT.Heavy MAAT.Fock.Tail MAAT.Fock.Cut MAAT.Fock.Rigidity MAAT.Fermion
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192


/-- A weighted supporting line, retaining the shared B costs. -/
lemma support_high {a b c d e U R h x y z u v w : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hu : 0 ≤ U) (hr : 0 ≤ R) (he : U+R=e)
    (hi : 0 ≤ h) (hl : h ≤ b)
    (hx : x^2 ≤ 4*a*U) (hy : y^2 ≤ 4*d*h) (hz : 3*z^2 ≤ 4*c^2)
    (hq : u^2 ≤ 4*U*(b-h)) (hrem : v^2 ≤ 4*b*R) (hw : w^2 ≤ 6*c*d) :
    x+y+z+0.36*(u+v+w) ≤ 2.378*(a+b+c+d+e) - 0.4821*(4*a+3*b+2*c+d) := by
  have jo := (CoupledAB.joint b d 1 U (0.36^2*R) (0.36^2) h y (0.36*u)
    (0.36^2*v) (by linarith only [hy]) (by linarith only [hq]) (by linarith only [hrem])
    (by linarith only [hd]) (by positivity) hi hl).1
  have xx : x ≤ 0.4487*a+U*10000/4487 := by
    by_contra! h
    linarith only [hx,mul_pos (sub_pos.mpr h) (show 0 < x+(0.4487*a+U*10000/4487) by
      linarith only [h,ha,hu]),sq_nonneg (0.4487*a-U*10000/4487)]
  have yy : y+0.36*u ≤ 0.8762*b+(d+0.36^2*U)*5000/4381 := by
    by_contra! h
    have e := mul_pos (sub_pos.mpr h) (show 0 < (y+0.36*u)+(0.8762*b+(d+0.36^2*U)*5000/4381) by
      linarith only [h,hb,hd,hu])
    linarith only [jo,e,sq_nonneg (0.8762*b-(d+0.36^2*U)*5000/4381)]
  have zz : z ≤ 1.155*c := by
    by_contra! h
    linarith only [hz,mul_pos (sub_pos.mpr h) (show 0 < z+1.155*c by linarith only [hc,h]),sq_nonneg c]
  have vv : 0.36*v ≤ 0.0546*b+0.36^2*5000/273*R := by
    by_contra! h
    linarith only [hrem,mul_pos (sub_pos.mpr h) (show 0 < 0.36*v+(0.0546*b+0.36^2*5000/273*R) by
      linarith only [h,hb,hr]),sq_nonneg (0.0546*b-0.36^2*5000/273*R)]
  have ww : 0.36*w ≤ 0.7535*d+1.5*0.36^2*c*2000/1507 := by
    by_contra! h
    linarith only [hw,mul_pos (sub_pos.mpr h) (show 0 < 0.36*w+(0.7535*d+1.5*0.36^2*c*2000/1507) by
      linarith only [h,hc,hd]),sq_nonneg (0.7535*d-1.5*0.36^2*c*2000/1507)]
  linarith only [xx,yy,zz,vv,ww,ha,hb,hc,hd,hu,hr,he]

lemma combine_high {a b c d e M Z x y z s U R h q r : ℝ} (P : Parts a b c d e M Z x y s U R h q r)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hm : 0 < M) (hz : 0 < Z) (hg : 3*z^2 ≤ 4*c^2*M) (he : x+y+z=M) :
    Real.sqrt M+0.36*Real.sqrt Z ≤ 2.378*(a+b+c+d+e) - 0.4821*(4*a+3*b+2*c+d) := by
  obtain ⟨hu,hr,er,pr,hi,hl,hp,hq,hrem,add,hw,_⟩ := P
  let m := Real.sqrt M
  let t := Real.sqrt Z
  have pm : 0 < m := Real.sqrt_pos.mpr hm
  have pt : 0 < t := Real.sqrt_pos.mpr hz
  have mm : m^2=M := Real.sq_sqrt hm.le
  have tt : t^2=Z := Real.sq_sqrt hz.le
  have l := support_high (x:=x/m) (y:=y/m) (z:=z/m) (u:=q/t) (v:=r/t) (w:=(Z-s)/t)
    ha hb hc hd hu hr er hi hl
    (by rw [div_pow,mm,div_le_iff₀ hm];linarith only [pr])
    (by rw [div_pow,mm,div_le_iff₀ hm];linarith only [hp])
    (by rw [div_pow,mm,← mul_div_assoc,div_le_iff₀ hm];exact hg)
    (by rw [div_pow,tt,div_le_iff₀ hz];linarith only [hq])
    (by rw [div_pow,tt,div_le_iff₀ hz];exact hrem)
    (by rw [div_pow,tt,div_le_iff₀ hz];exact hw)
  rw [← add_div,← add_div,← add_div,← add_div,he,← add,add_sub_cancel,
      show M/m=m by rw [← mm];field_simp,show Z/t=t by rw [← tt];field_simp] at l
  exact l

theorem weighted_high (X : Four) (n : N X=1) (hm : 0 < en (core X)) (hz : 0 < Z X) :
    Real.sqrt (en (core X))+0.36*Real.sqrt (Z X) ≤ 2.378-0.4821*Cut.H X := by
  obtain ⟨U,R,h,q,r,w⟩ := parts_nonzero X hm
  have k : ax X+bf X+br (oct0 (C X)) (core X)=en (core X) := by
    rw [ax,bf,← br_add,← br_add,← expansion4 X];rfl
  have u := combine_high w (nn _) (nn _) (nn _) (nn _) hm hz (middle X) k
  obtain ⟨a,b,_,l⟩ := totals X
  unfold massAt at a b l
  unfold A B C F E at u
  linarith only [a,b,l,u,n]

end MAAT.Fock.Cap.AB
