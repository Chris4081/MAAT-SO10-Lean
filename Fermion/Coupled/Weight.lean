import Coupled.Line
noncomputable section
namespace MAAT.Fock.Cap.AB
open MAAT.Cone MAAT.Heavy MAAT.Fock.Tail MAAT.Fock.Cut MAAT.Fock.Rigidity MAAT.Fermion
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192


lemma combine {a b c d e M Z x y z s U R h q r : ℝ} (P : Parts a b c d e M Z x y s U R h q r)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hm : 0 < M) (hz : 0 < Z) (hg : 3*z^2 ≤ 4*c^2*M) (he : x+y+z=M) :
    Real.sqrt M+0.18*Real.sqrt Z ≤ 2.007*(a+b+c+d+e) - 0.3745*(4*a+3*b+2*c+d) := by
  obtain ⟨hu,hr,er,pr,hi,hl,hp,hq,hrem,add,hw,_⟩ := P
  let m := Real.sqrt M
  let t := Real.sqrt Z
  have pm : 0 < m := Real.sqrt_pos.mpr hm
  have pt : 0 < t := Real.sqrt_pos.mpr hz
  have mm : m^2=M := Real.sq_sqrt hm.le
  have tt : t^2=Z := Real.sq_sqrt hz.le
  have l := support_line (x:=x/m) (y:=y/m) (z:=z/m) (u:=q/t) (v:=r/t) (w:=(Z-s)/t)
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

theorem weighted_line (X : Four) (n : N X=1) (hm : 0 < en (core X)) (hz : 0 < Z X) :
    Real.sqrt (en (core X))+0.18*Real.sqrt (Z X) ≤ 2.007-0.3745*Cut.H X := by
  obtain ⟨U,R,h,q,r,w⟩ := parts_nonzero X hm
  have k : ax X+bf X+br (oct0 (C X)) (core X)=en (core X) := by
    rw [ax,bf,← br_add,← br_add,← expansion4 X];rfl
  have u := combine w (nn _) (nn _) (nn _) (nn _) hm hz (middle X) k
  obtain ⟨a,b,_,l⟩ := totals X
  unfold massAt at a b l
  unfold A B C F E at u
  linarith only [a,b,l,u,n]

end MAAT.Fock.Cap.AB
