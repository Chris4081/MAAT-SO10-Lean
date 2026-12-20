import FourthCheck.Joint
import Fourth
noncomputable section
namespace MAAT.Fock.Cap.AB
open MAAT.Cone MAAT.Heavy MAAT.Fock.Tail MAAT.Fock.Cut MAAT.Fock.Rigidity MAAT.Fermion
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192

/-- The measured projection l is part of the fourth tuple. -/
theorem reconstruction {X : Four} {μ ν : ℝ} (hd : TM X=Matrix.diagonal levels)
    (n : N X=1) (st : Critical X μ ν)
    (ha : N (A X)=157/360) (hb : N (B X)=1/12) (hc : N (C X)=109/360)
    (hd1 : N (F X)=1/15) (he : N (E X)=1/9)
    (hm : en (core X)=121/144) (hz : Z X=49/250)
    (hw : wedgeSq X=29/25) (hl : ff X= -4561/2046000) :
    ∃ z, z*(11/12)=br (oct0 (C X)) (core X) ∧ z=5843599/16879500 ∧
      1.143*(109/360) ≤ z ∧ cfv X=49/250-129367/3069000 := by
  have b := var_value hd n
  rw [ha,hb,hc,hd1,he] at b
  have g : energy2 X=2227/18000 := by rw [energy2,hm,hz,hw];norm_num
  have j := (jy hd).2
  rw [hw,hz,g] at j
  have mult := (first_bounds hd n st (by rw [hw]; norm_num)).2.2.2.1
  rw [j,b,hw] at mult
  obtain ⟨px,py⟩ := ab_eq hd n st
  obtain ⟨pe,_,_⟩ := remaining hd n st
  have f := low_parts X
  rw [hl,g] at f
  rw [ha,hw] at px
  rw [hb,hw] at py
  rw [he,hw] at pe
  have ztot := core_sum X
  rw [hm] at ztot
  let z := br (oct0 (C X)) (core X)*12/11
  have zz : z*(11/12)=br (oct0 (C X)) (core X) := by unfold z;ring
  refine ⟨z,zz,?_⟩
  apply Fourth.recover (ax X) (bf X + be X) (ax X + be X + ce X) (be X)
     (bf X*12/11) z (cfv X) μ
  · linarith only [mult]
  · linarith only [px]
  · linarith only [py]
  · linarith only [pe]
  · linarith only [f]
  · ring
  · linarith only [zz,ztot]
  · linarith only [band_add X,hz]

theorem exclude_fourth {X : Four} {μ ν : ℝ} (hd : TM X=Matrix.diagonal levels)
    (n : N X=1) (st : Critical X μ ν)
    (ha : N (A X)=157/360) (hb : N (B X)=1/12) (hc : N (C X)=109/360)
    (hd1 : N (F X)=1/15) (he : N (E X)=1/9)
    (hm : en (core X)=121/144) (hz : Z X=49/250)
    (hw : wedgeSq X=29/25) (hl : ff X= -4561/2046000) : False := by
  obtain ⟨z,zz,_,h,w⟩ := reconstruction hd n st ha hb hc hd1 he hm hz hw hl
  have k := direct_filter X (11/12) z (by rw [hm];norm_num) zz (by rw [hm];norm_num)
    (by rw [hc];norm_num) (by rw [hc];exact h.trans (le_abs_self z))
  rw [hc,hd1,hz] at k
  exact Fourth.impossible (cfv X) (by linarith only [k]) w

end MAAT.Fock.Cap.AB
