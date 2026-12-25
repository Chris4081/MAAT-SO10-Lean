import Range91.Threshold
import Range91.Coupled
import Global.NestedRows
import Global.ScalarTail

/-! Spectral cuts for W ≥ 167/135. The homogeneous row constraints are those
of Range91. Their completion-of-square centres depend on the target. -/
noncomputable section
namespace Spec91.B
open Fock16 Purity16 Finset CPair SharedR DoubleStep Range91
set_option maxHeartbeats 8400000
set_option maxRecDepth 9000

theorem extremes (W a j : ℝ) (hw : 167/135 ≤ W) (h : SharedR.High W a) (l : SharedR.Low W j) :
    a ≤ 0.72286 ∧ 0.08421 ≤ j := by
  obtain ⟨R,P,c,G,prod,gain,cs,scaled⟩ := h
  obtain ⟨r,k,p,nn,hi,h9,h10,hs⟩ := l
  constructor
  · by_contra! big
    linarith only [big,hw,prod,gain,cs,scaled,sq_nonneg (G-400*(1-a)/351),sq_nonneg (a-0.72286)]
  · by_contra! bad
    linarith only [hw,nn,bad,hi,h9,h10,hs,mul_nonneg nn (sub_nonneg.mpr bad.le),sq_nonneg j]

theorem three (W a b c : ℝ) (hw : 167/135 ≤ W)
    (hu : a ≤ 0.72286) (ab : b ≤ a) (bc : c ≤ b)
    (h : DoubleStep.Top3 W (a+b+c) ((3-(a+b+c))^2/3)) :
    a+b+c < 2.02375 := by
  by_contra! hL
  obtain ⟨A,B,C,E,p,q,ha,hb,hc,he,tot,deg,hp,hq,pp,qq,bnd⟩ := h
  have p1 : p ≤ (1.785-3*0.40824)*A+1.785*E := by
    by_contra! bad
    linarith only [pp,mul_nonneg ha he,sq_nonneg ((1.785-3*0.40824)*A-1.785*E),
      mul_pos (sub_pos.mpr bad) (show 0 < p+((1.785-3*0.40824)*A+1.785*E) by linarith)]
  have q1 : q ≤ (1.785-2*0.40824)*B+(1.785-0.40824)*C := by
    by_contra! bad
    linarith only [qq,mul_nonneg hb hc,sq_nonneg ((1.785-2*0.40824)*B-(1.785-0.40824)*C),
      mul_pos (sub_pos.mpr bad) (show 0 < q+((1.785-2*0.40824)*B+(1.785-0.40824)*C) by linarith)]
  have cut : p+q ≤ 1.785-0.40824*2.02375 := by linarith
  have u := pow_le_pow_left₀ (add_nonneg hp hq) cut 2

  have qv := pow_le_pow_left₀ (show 0 ≤ 3-(a+b+c) by linarith)
    (show 3-(a+b+c) ≤ 3-2.02375 by linarith only [hL]) 2
  linarith only [hw,bnd,u,qv]

theorem cut0 (W m n p : ℝ) (hw : 167/135 ≤ W)
    (hn : 0 ≤ n) (h : Two 1 W m n p) :
    37179/100000 < n+1*m := by
  by_contra! hbad
  have z : 0 ≤ 37179/100000-1*m-n := by linarith only [hbad]
  linarith only [h (441/250) (by norm_num),hw,sq_nonneg (p-(62500*m/1149443 + 1494943*n/2298886 - 117625/1149443)),
    sq_nonneg (m-9406930413015929/50605151575100000),z,sq_nonneg (37179/100000-1*m-n),mul_nonneg z hn]
#print axioms cut0

theorem cut1 (W m n p : ℝ) (hw : 167/135 ≤ W)
    (hn : 0 ≤ n) (h : Two 1 W m n p) :
    7931/20000 < n+57/50*m := by
  by_contra! hbad
  have z : 0 ≤ 7931/20000-57/50*m-n := by linarith only [hbad]
  linarith only [h (147/100) (by norm_num),hw,sq_nonneg (p-(10000*m/143627 + 193027*n/287254 - 17350/143627)),
    sq_nonneg (m-73267048092503/434874981016400),z,sq_nonneg (7931/20000-57/50*m-n),mul_nonneg z hn]
#print axioms cut1

theorem cut2 (W m n p : ℝ) (hw : 167/135 ≤ W)
    (hn : 0 ≤ n) (h : Two 1 W m n p) :
    21107/50000 < n+13/10*m := by
  by_contra! hbad
  have z : 0 ≤ 21107/50000-13/10*m-n := by linarith only [hbad]
  linarith only [h (153/125) (by norm_num),hw,sq_nonneg (p-(15625*m/177977 + 247477*n/355954 - 50375/355954)),
    sq_nonneg (m-1005063790973161/6612184247995000),z,sq_nonneg (21107/50000-13/10*m-n),mul_nonneg z hn]
#print axioms cut2

theorem cut3 (W m n p : ℝ) (hw : 167/135 ≤ W)
    (hn : 0 ≤ n) (h : Two 1 W m n p) :
    46421/100000 < n+8/5*m := by
  by_contra! hbad
  have z : 0 ≤ 46421/100000-8/5*m-n := by linarith only [hbad]
  linarith only [h (917/1000) (by norm_num),hw,sq_nonneg (p-(1000000*m/8190667 + 12024667*n/16381334 - 1458500/8190667)),
    sq_nonneg (m-241854431403449981/1864530038077760000),z,sq_nonneg (46421/100000-8/5*m-n),mul_nonneg z hn]
#print axioms cut3

theorem cut4 (W m n p : ℝ) (hw : 167/135 ≤ W)
    (hn : 0 ≤ n) (h : Two 1 W m n p) :
    5007/10000 < n+19/10*m := by
  by_contra! hbad
  have z : 0 ≤ 5007/10000-19/10*m-n := by linarith only [hbad]
  linarith only [h (29/40) (by norm_num),hw,sq_nonneg (p-(1600*m/10363 + 15883*n/20726 - 2180/10363)),
    sq_nonneg (m-570693493483/4997586911000),z,sq_nonneg (5007/10000-19/10*m-n),mul_nonneg z hn]
#print axioms cut4

theorem cut5 (W m n p : ℝ) (hw : 167/135 ≤ W)
    (hn : 0 ≤ n) (h : Two 1 W m n p) :
    1307/2500 < n+21/10*m := by
  by_contra! hbad
  have z : 0 ≤ 1307/2500-21/10*m-n := by linarith only [hbad]
  linarith only [h (317/500) (by norm_num),hw,sq_nonneg (p-(250000*m/1435467 + 2252467*n/2870934 - 109750/478489)),
    sq_nonneg (m-2592366512367217/24494509637687750),z,sq_nonneg (1307/2500-21/10*m-n),mul_nonneg z hn]
#print axioms cut5

theorem major (W j r u x R : ℝ) (hj : 0.08421 ≤ j) (floor : W-R ≤ 6*j*(1-j))
    (rr : R ≤ 4*x*(1-j-x))
    (a : Again (1+1.44*j) (2.44*W-1.44*R) (2.44*r-1.44*x) (2.44*u-1.44*x))
    (z : ℝ) (hz : r ≤ z) : W ≤ Q j z u := by
  have p := (again _ _ _ _ a).trans (grow _ _ (2.44*z-1.44*x) _
    (by linarith only [hj]) a.1 a.2.1 (by linarith only [hz]))
  unfold G at p
  unfold Q
  linarith only [floor,rr,p,sq_nonneg (x-(-855080875*j/1422939467 - 1501477607*z/5691757868 + 1374448950*u/1422939467 + 112200000/1422939467))]

theorem nested_cut (W j t z R : ℝ) (hw : 167/135 ≤ W) (hj : 0.08421 ≤ j)
    (jt : j ≤ t) (tz : t ≤ z) (floor : W-R ≤ 6*j*(1-j)) (h : Nested W j t z R) :
    0.75168 < z+1.2*t+1.6*j := by
  obtain ⟨r,u,x,rt,uz,rr,a⟩ := h
  have m := major W j r u x R hj floor rr a
  by_contra! bad
  let e : ℝ := (0.75168-1.6*j)*5/11
  let f : ℝ := 0.75168-2.8*j
  have E : Q j e e < 167/135 := by
    unfold Q e
    linarith only [sq_nonneg (j-512891061697661/2917124006524000)]
  have F : Q j j f < 167/135 := by
    unfold Q f
    linarith only [sq_nonneg (j-622387853012233714/3818142100602124375)]
  by_cases small : u ≤ e
  · have t1 := m e (by unfold e; linarith only [bad,rt,tz])
    have step : Q j e u ≤ Q j e e := by
      have n := sub_nonneg.mpr small
      have p := mul_nonneg n (sub_nonneg.mpr hj)
      have v := sq_nonneg (e-u)
      unfold Q
      unfold e at *
      linarith only [n,p,v]
    exact (not_lt.mpr hw) ((t1.trans step).trans_lt E)
  have l := sub_nonneg.mpr (le_of_not_ge small)
  have h : 0 ≤ f-u := by unfold f; linarith only [bad,uz,jt]
  have w := mul_nonneg l h
  let y : ℝ := (0.75168-1.6*j-u)*5/6
  have t2 := m y (by unfold y; linarith only [bad,rt,uz])
  let D : ℝ := 6315196312779847*j/6127888814635500 - 1198414446680582341/11489791527441562500
  by_cases pos : 0 ≤ D
  · have step : Q j y u ≤ Q j j f := by
      have p := mul_nonneg h pos
      unfold Q y f
      unfold e f D at *
      linarith only [p,w]
    exact (not_lt.mpr hw) ((t2.trans step).trans_lt F)
  · have step : Q j y u ≤ Q j e e := by
      have p := mul_nonneg l (neg_nonneg.mpr (le_of_not_ge pos))
      unfold Q y e
      unfold e f D at *
      linarith only [p,w]
    exact (not_lt.mpr hw) ((t2.trans step).trans_lt E)


theorem nested91 (x : Space) (hx : grade 4 x) (n : ‖x‖^2=1)
    (diag : Diagonal x) (o : Antitone (occ x))
    (big : 167/135 ≤ wt (coeff x))
    (th : 7931/20000 < occ x 7+57/50*occ x 9)
    (bad : occ x 5+1.2*occ x 7+1.6*occ x 9 ≤ 0.75168) :
    SharedR.Nested (wt (coeff x)) (occ x 9) (occ x 7) (occ x 5) (remW x 9) := by
  obtain ⟨a,ha,a7,rem,z7,z5,z⟩ := nested_rows x hx n diag o
  have a5 := compressed_axis ha.space (by decide : (5:Orb) ∈ bottom)
  let d := dil a 9 0
  let m := min (occ d 7) (occ d 5)
  let b := after a 9 1.44
  have r7 := residual _ _ _ (by decide) z7
  have r5 := residual _ _ _ (by decide) z5
  rw [ha.unit,ha.last,rem] at r7 r5
  have r : remW x 9 ≤ 4*m*(1-occ x 9-m) := by
    rcases le_total (occ d 7) (occ d 5) with h|h
    · rw [show m = occ d 7 from min_eq_left h];exact r7
    rw [show m = occ d 5 from min_eq_right h];exact r5
  obtain ⟨gb,nb,wb,q⟩ := after_all a ha.grade4 9 1.44 (by norm_num)
  rw [ha.unit,ha.last] at nb
  rw [ha.energy,rem,show (1:ℝ)+1.44=2.44 by norm_num] at wb
  have s (i : Orb) : occ b i = 2.44*occ a i - 1.44*occ d i := by
    simpa only [show (1:ℝ)+1.44=2.44 by norm_num] using q i
  let adj (i : Orb) := (occ b i + 1.44*m)/2.44
  have reduce (i : Orb) : 2.44*adj i - 1.44*m = occ b i := by unfold adj;ring
  have le (i : Orb) (hi : m ≤ occ d i) : adj i ≤ occ a i := by
    linarith only [s i,reduce i,hi]
  refine ⟨adj 7,adj 5,m,(le 7 (min_le_left _ _)).trans a7,
    (le 5 (min_le_right _ _)).trans a5,r,?_⟩
  rw [reduce,reduce,←nb,←wb]
  have nextStep := after_base b gb 7 5 1.07 (by norm_num)
  rw [show (1:ℝ)+1.07=2.07 by norm_num] at nextStep
  refine ⟨sq_nonneg _,?_,_,_,residual _ _ _ (by decide) z,nextStep⟩
  have floor := incident x hx 9
  rw [n] at floor
  have pos : 0 ≤ occ x 9 := sq_nonneg _
  have xd : 0 ≤ occ d 5 := sq_nonneg _
  have quarter : remW x 9 ≤ 4 * occ d 5 := by
    change remW x 9 ≤ 4 * occ d 5 * (1-occ x 9-occ d 5) at r5
    linarith only [r5,mul_nonneg pos xd,sq_nonneg (occ d 5)]
  unfold remW at quarter
  change 2*occ b 5 ≤ ‖b‖^2
  change ‖b‖^2 = _ at nb
  have ub : occ x 9 ≤ 1 := by linarith only [putnorm x 9,n,sq_nonneg ‖put 9 x‖]
  linarith only [s 5,nb,a5,bad,th,floor,big,quarter,ub,sq_nonneg (occ x 9-0.2)]

#print axioms extremes
#print axioms three
#print axioms nested_cut
#print axioms nested91
end Spec91.B
