import Coupled.Stationary
import Coupled.Split
noncomputable section
namespace MAAT.Fock.Cap.AB
open MAAT.Cone MAAT.Heavy MAAT.Fock.Tail MAAT.Fock.Cut MAAT.Fock.Rigidity MAAT.Fermion
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192


lemma reject_static {x p s U R h q r : ℝ}
    (w : Parts (7/18) (2/9) (1/6) (1/9) (1/9) (169/225) (17/45) x p s U R h q r)
    (hx : x=(7/17)*(13/15)) (hy : p=(3/10)*(13/15)) : False := by
  obtain ⟨_,_,sum,pr,_,_,hp,hq,hr,add,hw,_⟩ := w
  rw [hx] at pr
  rw [hy] at hp
  let k := Real.sqrt (17/45)
  have hk : k^2=17/45 := Real.sq_sqrt (by norm_num)
  apply CoupledAB.impossible_geometry U R h (q/k) (r/k) ((17/45-s)/k)
    (by linarith only [pr]) sum (by linarith only [hp])
  · rw [div_pow,hk];linarith only [hq]
  · rw [div_pow,hk];linarith only [hr]
  · rw [div_pow,hk];linarith only [hw]
  · rw [← add_div,← add_div,← add,add_sub_cancel,div_pow,hk]
    norm_num

theorem reject_geometry (X : Four)
    (a : N (A X)=7/18) (b : N (B X)=2/9) (c : N (C X)=1/6)
    (d : N (F X)=1/9) (e : N (E X)=1/9) (m : en (core X)=169/225) (z : Z X=17/45)
    (x : ax X=(7/17)*(13/15)) (y : bf X=(3/10)*(13/15)) : False := by
  obtain ⟨U,R,h,q,r,w⟩ := split_data X (by rw [a];norm_num) (by rw [m];norm_num)
  rw [a,b,c,d,e,m,z] at w
  exact reject_static w x y

theorem reject_stationary (X : Four) (hd : TM X=Matrix.diagonal levels) (n : N X=1)
    (ν : ℝ) (st : Critical X (4023/3400) ν)
    (a : N (A X)=7/18) (b : N (B X)=2/9)
    (d : N (F X)=1/9) (e : N (E X)=1/9) (m : en (core X)=169/225)
    (z : Z X=17/45) (v : wedgeSq X=29/25) : False := by
  obtain ⟨U,R,h,q,r,w,jo⟩ := joint_data X (by rw [a];norm_num) (by rw [m];norm_num)
  obtain ⟨px,py⟩ := ab_eq hd n st
  rw [a,b,d,e,m,z] at w
  rw [b,d,m,z] at jo
  rw [a,v] at px
  rw [b,v] at py
  obtain ⟨_,_,sum,pr,_,_,_,_,hr,add,_⟩ := w
  rw [px] at pr
  exact CoupledAB.obstruction U R (bf X) q r pr sum jo hr (by linarith only [add,py])

end MAAT.Fock.Cap.AB
