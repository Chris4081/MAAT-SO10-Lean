import Range91.Threshold
import Range91.Coupled
import New91.Top5

/-! Spectral cuts for W ≥ 109/90. The homogeneous row constraints are those
of Range91. Their completion-of-square centres depend on the target. -/
noncomputable section
namespace Spec90.M
open Fock16 Purity16 Finset CPair SharedR DoubleStep Range91
set_option maxHeartbeats 8400000
set_option maxRecDepth 9000

theorem extremes (W a j : ℝ) (hw : 109/90 ≤ W) (h : SharedR.High W a) (l : SharedR.Low W j) :
    a ≤ 0.73356 ∧ 0.06208 ≤ j := by
  obtain ⟨R,P,c,G,prod,gain,cs,scaled⟩ := h
  obtain ⟨r,k,p,nn,hi,h9,h10,hs⟩ := l
  constructor
  · by_contra! big
    linarith only [big,hw,prod,gain,cs,scaled,sq_nonneg (G-400*(1-a)/351),sq_nonneg (a-0.73356)]
  · by_contra! bad
    linarith only [hw,nn,bad,hi,h9,h10,hs,mul_nonneg nn (sub_nonneg.mpr bad.le),sq_nonneg j]

theorem cut0 (W m n p : ℝ) (hw : 109/90 ≤ W)
    (hn : 0 ≤ n) (h : Two 1 W m n p) :
    18077/50000 < n+1*m := by
  by_contra! hbad
  have z : 0 ≤ 18077/50000-1*m-n := by linarith only [hbad]
  linarith only [h (1839/1000) (by norm_num),hw,sq_nonneg (p-(1000000*m/19501763 + 25179763*n/39003526 - 1919500/19501763)),
    sq_nonneg (m-21673201870807679/119891178441350000),z,sq_nonneg (18077/50000-1*m-n),mul_nonneg z hn]
#print axioms cut0

theorem cut1 (W m n p : ℝ) (hw : 109/90 ≤ W)
    (hn : 0 ≤ n) (h : Two 1 W m n p) :
    7711/20000 < n+57/50*m := by
  by_contra! hbad
  have z : 0 ≤ 7711/20000-57/50*m-n := by linarith only [hbad]
  linarith only [h (763/500) (by norm_num),hw,sq_nonneg (p-(250000*m/3772507 + 5035507*n/7545014 - 440750/3772507)),
    sq_nonneg (m-270034311294024059/1657725452903173200),z,sq_nonneg (7711/20000-57/50*m-n),mul_nonneg z hn]
#print axioms cut1

theorem cut2 (W m n p : ℝ) (hw : 109/90 ≤ W)
    (hn : 0 ≤ n) (h : Two 1 W m n p) :
    20513/50000 < n+13/10*m := by
  by_contra! hbad
  have z : 0 ≤ 20513/50000-13/10*m-n := by linarith only [hbad]
  linarith only [h (253/200) (by norm_num),hw,sq_nonneg (p-(40000*m/474427 + 655627*n/948854 - 65300/474427)),
    sq_nonneg (m-6029974279683099/41120428547995000),z,sq_nonneg (20513/50000-13/10*m-n),mul_nonneg z hn]
#print axioms cut2

theorem cut3 (W m n p : ℝ) (hw : 109/90 ≤ W)
    (hn : 0 ≤ n) (h : Two 1 W m n p) :
    45057/100000 < n+8/5*m := by
  by_contra! hbad
  have z : 0 ≤ 45057/100000-8/5*m-n := by linarith only [hbad]
  linarith only [h (943/1000) (by norm_num),hw,sq_nonneg (p-(1000000*m/8439747 + 12325747*n/16879494 - 490500/2813249)),
    sq_nonneg (m-215751329574168237/1736321713698560000),z,sq_nonneg (45057/100000-8/5*m-n),mul_nonneg z hn]
#print axioms cut3

theorem cut4 (W m n p : ℝ) (hw : 109/90 ≤ W)
    (hn : 0 ≤ n) (h : Two 1 W m n p) :
    24259/50000 < n+19/10*m := by
  by_contra! hbad
  have z : 0 ≤ 24259/50000-19/10*m-n := by linarith only [hbad]
  linarith only [h (93/125) (by norm_num),hw,sq_nonneg (p-(15625*m/103697 + 158197*n/207394 - 42875/207394)),
    sq_nonneg (m-234146690255911/2184613769755000),z,sq_nonneg (24259/50000-19/10*m-n),mul_nonneg z hn]
#print axioms cut4

theorem cut5 (W m n p : ℝ) (hw : 109/90 ≤ W)
    (hn : 0 ≤ n) (h : Two 1 W m n p) :
    25299/50000 < n+21/10*m := by
  by_contra! hbad
  have z : 0 ≤ 25299/50000-21/10*m-n := by linarith only [hbad]
  linarith only [h (649/1000) (by norm_num),hw,sq_nonneg (p-(1000000*m/5859603 + 9157603*n/11719206 - 441500/1953201)),
    sq_nonneg (m-718095987482200089/7169518035812155000),z,sq_nonneg (25299/50000-21/10*m-n),mul_nonneg z hn]
#print axioms cut5

theorem floor (x : Space) (hx : grade 4 x) (n : ‖x‖^2=1)
    (tr : ∑ i, occ x i = 4) (s : ∑ i, occ x i ^ 2 = 56/27) (i : Orb)
    (hw : 109/90 ≤ wt (coeff x)) : 0.09369 ≤ occ x i := by
  have d : D x = 52/27 := by rw [D,n,s];norm_num
  have a := removal x hx n i
  have b := rescale x hx n i 4.1 (by norm_num)
  rw [d] at a b
  have hs := center_cs x hx tr s i (-10/143)
  have nn : 0 ≤ occ x i := sq_nonneg _
  by_contra! bad
  linarith only [hw,nn,bad,a,b,hs,mul_nonneg nn (sub_nonneg.mpr bad.le),
    sq_nonneg (occ x i),sq_nonneg (occ x i - 0.09369)]
#print axioms floor

#print axioms extremes
end Spec90.M
