import Range91.Threshold
import Range91.Coupled
import New91.Top5

/-! Spectral cuts for W ≥ 32/27. The homogeneous row constraints are those
of Range91. Their completion-of-square centres depend on the target. -/
noncomputable section
namespace Spec90.A
open Fock16 Purity16 Finset CPair SharedR DoubleStep Range91
set_option maxHeartbeats 8400000
set_option maxRecDepth 9000

theorem extremes (W a j : ℝ) (hw : 32/27 ≤ W) (h : SharedR.High W a) (l : SharedR.Low W j) :
    a ≤ 0.74426 ∧ 0.03859 ≤ j := by
  obtain ⟨R,P,c,G,prod,gain,cs,scaled⟩ := h
  obtain ⟨r,k,p,nn,hi,h9,h10,hs⟩ := l
  constructor
  · by_contra! big
    linarith only [big,hw,prod,gain,cs,scaled,sq_nonneg (G-400*(1-a)/351),sq_nonneg (a-0.74426)]
  · by_contra! bad
    linarith only [hw,nn,bad,hi,h9,h10,hs,mul_nonneg nn (sub_nonneg.mpr bad.le),sq_nonneg j]

theorem three (W a b c : ℝ) (hw : 32/27 ≤ W)
    (hu : a ≤ 0.74426) (ab : b ≤ a) (bc : c ≤ b)
    (h : DoubleStep.Top3 W (a+b+c) ((3-(a+b+c))^2/3)) :
    a+b+c < 2.06039 := by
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
  have cut : p+q ≤ 1.785-0.40824*2.06039 := by linarith
  have u := pow_le_pow_left₀ (add_nonneg hp hq) cut 2

  have qv := pow_le_pow_left₀ (show 0 ≤ 3-(a+b+c) by linarith)
    (show 3-(a+b+c) ≤ 3-2.06039 by linarith only [hL]) 2
  linarith only [hw,bnd,u,qv]

theorem cut0 (W m n p : ℝ) (hw : 32/27 ≤ W)
    (hn : 0 ≤ n) (h : Two 1 W m n p) :
    8787/25000 < n+1*m := by
  by_contra! hbad
  have z : 0 ≤ 8787/25000-1*m-n := by linarith only [hbad]
  linarith only [h (479/250) (by norm_num),hw,sq_nonneg (p-(62500*m/1292323 + 1656823*n/2584646 - 122375/1292323)),
    sq_nonneg (m-2108240013141577/11995717441775000),z,sq_nonneg (8787/25000-1*m-n),mul_nonneg z hn]
#print axioms cut0

theorem cut1 (W m n p : ℝ) (hw : 32/27 ≤ W)
    (hn : 0 ≤ n) (h : Two 1 W m n p) :
    37477/100000 < n+57/50*m := by
  by_contra! hbad
  have z : 0 ≤ 37477/100000-57/50*m-n := by linarith only [hbad]
  linarith only [h (791/500) (by norm_num),hw,sq_nonneg (p-(250000*m/3959043 + 5250043*n/7918086 - 149250/1319681)),
    sq_nonneg (m-338824338053224049/2145806844971018000),z,sq_nonneg (37477/100000-57/50*m-n),mul_nonneg z hn]
#print axioms cut1

theorem cut2 (W m n p : ℝ) (hw : 32/27 ≤ W)
    (hn : 0 ≤ n) (h : Two 1 W m n p) :
    39861/100000 < n+13/10*m := by
  by_contra! hbad
  have z : 0 ≤ 39861/100000-13/10*m-n := by linarith only [hbad]
  linarith only [h (1307/1000) (by norm_num),hw,sq_nonneg (p-(1000000*m/12352747 + 16966747*n/24705494 - 1653500/12352747)),
    sq_nonneg (m-6761609617539866263/47986525851484790000),z,sq_nonneg (39861/100000-13/10*m-n),mul_nonneg z hn]
#print axioms cut2

theorem cut3 (W m n p : ℝ) (hw : 32/27 ≤ W)
    (hn : 0 ≤ n) (h : Two 1 W m n p) :
    43719/100000 < n+8/5*m := by
  by_contra! hbad
  have z : 0 ≤ 43719/100000-8/5*m-n := by linarith only [hbad]
  linarith only [h (97/100) (by norm_num),hw,sq_nonneg (p-(10000*m/87027 + 126427*n/174054 - 4950/29009)),
    sq_nonneg (m-4663258394031/39669427340000),z,sq_nonneg (43719/100000-8/5*m-n),mul_nonneg z hn]
#print axioms cut3

theorem cut4 (W m n p : ℝ) (hw : 32/27 ≤ W)
    (hn : 0 ≤ n) (h : Two 1 W m n p) :
    23499/50000 < n+19/10*m := by
  by_contra! hbad
  have z : 0 ≤ 23499/50000-19/10*m-n := by linarith only [hbad]
  linarith only [h (381/500) (by norm_num),hw,sq_nonneg (p-(250000*m/1697483 + 2578483*n/3394966 - 345250/1697483)),
    sq_nonneg (m-51677423922987991/506946449133355000),z,sq_nonneg (23499/50000-19/10*m-n),mul_nonneg z hn]
#print axioms cut4

theorem cut5 (W m n p : ℝ) (hw : 32/27 ≤ W)
    (hn : 0 ≤ n) (h : Two 1 W m n p) :
    48951/100000 < n+21/10*m := by
  by_contra! hbad
  have z : 0 ≤ 48951/100000-21/10*m-n := by linarith only [hbad]
  linarith only [h (83/125) (by norm_num),hw,sq_nonneg (p-(15625*m/93417 + 145417*n/186834 - 13875/62278)),
    sq_nonneg (m-297079123436781/3150690809510000),z,sq_nonneg (48951/100000-21/10*m-n),mul_nonneg z hn]
#print axioms cut5

theorem floor (x : Space) (hx : grade 4 x) (n : ‖x‖^2=1)
    (tr : ∑ i, occ x i = 4) (s : ∑ i, occ x i ^ 2 = 56/27) (i : Orb)
    (hw : 32/27 ≤ wt (coeff x)) : 0.08098 ≤ occ x i := by
  have d : D x = 52/27 := by rw [D,n,s];norm_num
  have a := removal x hx n i
  have b := rescale x hx n i 4.1 (by norm_num)
  rw [d] at a b
  have hs := center_cs x hx tr s i (-10/143)
  have nn : 0 ≤ occ x i := sq_nonneg _
  by_contra! bad
  linarith only [hw,nn,bad,a,b,hs,mul_nonneg nn (sub_nonneg.mpr bad.le),
    sq_nonneg (occ x i),sq_nonneg (occ x i - 0.08098)]
#print axioms floor

#print axioms extremes
#print axioms three
end Spec90.A
