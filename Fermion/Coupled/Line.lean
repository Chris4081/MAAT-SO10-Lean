import Coupled.Split
noncomputable section
namespace MAAT.Fock.Cap.AB
open MAAT.Cone MAAT.Heavy MAAT.Fock.Tail MAAT.Fock.Cut MAAT.Fock.Rigidity MAAT.Fermion
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192


/-- A weighted supporting line, retaining the shared B costs. -/
lemma support_line {a b c d e U R h x y z u v w : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hu : 0 ≤ U) (hr : 0 ≤ R) (he : U+R=e)
    (hi : 0 ≤ h) (hl : h ≤ b)
    (hx : x^2 ≤ 4*a*U) (hy : y^2 ≤ 4*d*h) (hz : 3*z^2 ≤ 4*c^2)
    (hq : u^2 ≤ 4*U*(b-h)) (hrem : v^2 ≤ 4*b*R) (hw : w^2 ≤ 6*c*d) :
    x+y+z+0.18*(u+v+w) ≤ 2.007*(a+b+c+d+e) - 0.3745*(4*a+3*b+2*c+d) := by
  have jo := (CoupledAB.joint b d 1 U (0.18^2*R) (0.18^2) h y (0.18*u)
    (0.18^2*v) (by linarith only [hy]) (by linarith only [hq]) (by linarith only [hrem])
    (by linarith only [hd]) (by positivity) hi hl).1
  have xx : x ≤ 0.508*a+U*250/127 := by
    by_contra! h
    linarith only [hx,mul_pos (sub_pos.mpr h) (show 0 < x+(0.508*a+U*250/127) by
      linarith only [h,ha,hu]),sq_nonneg (0.508*a-U*250/127)]
  have yy : y+0.18*u ≤ 0.866*b+(d+0.18^2*U)*500/433 := by
    by_contra! h
    have e := mul_pos (sub_pos.mpr h) (show 0 < (y+0.18*u)+(0.866*b+(d+0.18^2*U)*500/433) by
      linarith only [h,hb,hd,hu])
    linarith only [jo,e,sq_nonneg (0.866*b-(d+0.18^2*U)*500/433)]
  have zz : z ≤ 1.155*c := by
    by_contra! h
    linarith only [hz,mul_pos (sub_pos.mpr h) (show 0 < z+1.155*c by linarith only [hc,h]),sq_nonneg c]
  have vv : 0.18*v ≤ 0.0162*b+2*R := by
    by_contra! h
    linarith only [hrem,mul_pos (sub_pos.mpr h) (show 0 < 0.18*v+(0.0162*b+2*R) by
      linarith only [h,hb,hr]),sq_nonneg (0.0162*b-2*R)]
  have ww : 0.18*w ≤ 0.476*d+1.5*0.18^2*c*250/119 := by
    by_contra! h
    linarith only [hw,mul_pos (sub_pos.mpr h) (show 0 < 0.18*w+(0.476*d+1.5*0.18^2*c*250/119) by
      linarith only [h,hc,hd]),sq_nonneg (0.476*d-1.5*0.18^2*c*250/119)]
  linarith only [xx,yy,zz,vv,ww,ha,hb,hc,hd,hu,hr,he]

lemma parts_nonzero (X : Four) (hm : 0 < en (core X)) :
    ∃ U R h q r, Parts (N (A X)) (N (B X)) (N (C X)) (N (F X)) (N (E X))
      (en (core X)) (Z X) (ax X) (bf X) (be X) U R h q r := by
  rcases (nn (A X)).eq_or_lt with a|a
  · have x0 : A X = 0 := n_eq_zero a.symm
    have az : ax X=0 := by rw [ax,x0,mix_zero,br_zero]
    refine ⟨0,N (E X),N (B X),0,be X,le_rfl,nn _,zero_add _,?_,nn _,le_rfl,?_,?_,?_,by ring,?_,by norm_num⟩
    · rw [az];ring
    · have h := odd X
      change bf X ^ 2 ≤ 4*N (B X)*N (F X)*en (core X) at h
      linarith only [h]
    · ring_nf;exact le_rfl
    · have h := br_cs (mix (E X) (B X)) (band X)
      have k := mul_le_mul_of_nonneg_right (by_head X (B X)) (en_pos (band X))
      change en (mix (E X) (B X))*en (band X) ≤ 4*N (E X)*N (B X)*en (band X) at k
      unfold be Z
      linarith only [h,k]
    · rw [show Z X-be X=cfv X by linarith only [band_add X]]
      exact cf_test X X
  · exact split_data X a hm

end MAAT.Fock.Cap.AB
